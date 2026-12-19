import InletHinge261

/-! Secant projection stopped at the first alignment or node. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine Wheel
open Sct.Inlet (Route)
variable {a:Pair} {s t E z:ℝ}
private theorem h₀ : (1:ℝ)^2=1 := by norm_num
structure Bank (a:Pair) (z:ℝ):Prop where
  rail:a.RailData
  fits:z≤a.cap
  sector:∀t∈Ioo 0 z,Sct.Sector (a.turn t)
theorem Bank.rotor (h:a.Bank z) (ht:t∈Ioo 0 z):Rotor (a.turn t):=by
  apply rotates h.rail.good h₀ le_rfl
  · rw [a.axis_trace];exact ht.1.le
  rw [a.axis_trace,a.axis_index,←h.rail.squared]
  exact pow_lt_pow_left₀ (ht.2.trans_le h.fits) ht.1.le (by decide)
def Bank.channel (w:a.Bank z):Route where
  F := a.turn
  top := z
  cont := change_cont continuous_const continuous_const (a.cont.comp (continuous_id.sub continuous_const))
    (by intro t;rw [direct];exact one_ne_zero)
  simple t _ := (w.rail.turn_good t).1
  center t _ := (a.turn_index t).symm ▸ w.rail.index_pos
  rotor t ht := w.rotor ht
  trace t ht := (a.turn_trace t).symm ▸ ht.1
  good t _ := (w.rail.turn_good t).2.1
  lead t _ := (w.rail.turn_good t).2.2.1
  one t ht := w.sector t ht
  up t _ := w.rail.turn_up t
  polar t _ _ hk _ hx hp := (w.rail.west hk hx.le hp).1

  compare:=by
    intro t ht s hs K hk hm x hx
    by_cases he:s=t
    · subst s;simp
    have hd:=w.rail.index_pos.trans_eq (a.turn_index t).symm
    have hr:Rail.Shift (a.turn t) (a.turn s) (s-t):=by
      simpa only [turn,sub_sub_sub_cancel_right] using a.mark_shift h₀ (s-a.β) (t-a.β)
    have h:=Spoke.strict (w.rotor hs) (periodic_guard (w.rotor ht) hd hk hm)
      hk hm hd hx (a.rail w.rail.good w.rail.skew h₀ _) hr (sub_ne_zero.mpr he)
    exact ⟨fun hu=>h.1 (sub_pos.mpr hu),fun hu=>h.2 (sub_neg.mpr hu)⟩
namespace Bank
variable (w:a.Bank z)
include w
theorem stays (t : ℝ) : w.channel.Fits a.rightWing t := by
  rintro x K hk z ⟨p,hp,rfl⟩
  have hm := w.rail.on_right h₀ hk.guard hk.periodic hp
  rw [one_mul] at hm
  have hz : 0<(Lift.up p).2 := by rw [Lift.height]; exact inv_pos.mpr (Lift.speed_pos _)
  change (a.ρ-1)*(Lift.up p).2 ≤ (Lift.up p).1.1
  apply (le_div_iff₀ hz).mp
  change a.ρ-1 ≤ (affine (Lift.up p)).1
  rw [Lift.affine_up];exact hm.le

theorem rising (ht : 0<t) (hs : a.Rises t) : Limit.Inlet.Expands (a.turn t) a.rightWing := by
  have h:=w.rail
  refine ⟨by rw [(h.turn_good t).2.2.1];norm_num,?_⟩
  intro z hb hz hu
  have he := (finite_zero hu.ne' hz.2.1).2
  have hh : 0<tr (a.turn t) (affine z) := by
    have hc := a.frame h₀ (t-a.β)
    obtain ⟨p,hp⟩ := surj_frame hc (affine z)
    have hh : a.ρ-1≤(affine z).1 := (le_div_iff₀ hu).mpr hb
    rw [hp] at hh he
    have hx : a.ρ≤p.1 := by
      simp [act,reflect] at hh
      linarith
    have hy := (frame_zeros hc p).mp he
    rw [hp,turn,(hc.eigenvalues _).1]
    by_cases hr : p.2=0
    · rcases sq_eq_one_iff.mp (a.axis h.good hy hr) with h₁|h₁
      · rw [show p=(1,0) from Prod.ext h₁ hr,a.axis_trace];exact ht
      have hl := a.width h.good (by norm_num : (-1:ℝ)^2=1)
      linarith
    exact hs p hy hr hx
  have hv : radial (a.turn t) z=0 := by
    have hx := congrArg Prod.snd hz.2.1
    exact neg_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hu.ne')
  rw [Return.divS_affine _ hu.ne',hv,mul_zero,sub_zero]
  exact mul_pos hu hh


theorem terminal (ht:0<E) (hs:a.Rises E)
    (hn:E=z→∀K,(field (a.turn E)).PeriodicOrbit K → FourCycles.Surrounds K 0→False)
    (hw:E≤z) (he:E∈closure w.channel.seen) (hm:∀t∈w.channel.seen,t≤E):w.channel.Works:=by
  have h:=w.rail
  have hp:=w.rising ht hs
  have hf:∀ᶠ t in 𝓝 E,w.channel.Fits a.rightWing t:=.of_forall w.stays
  rcases hw.lt_or_eq with hu|hu
  · exact Sct.Inlet.Route.projection (L:=w.channel) ⟨ht,hu⟩ a.closed_right hp hf he hm
  by_contra hno
  let L:=w.channel
  have hi := h.turn_good E
  obtain ⟨x,hx,hfreq⟩ := Sct.Inlet.Route.at_boundary (L:=L) hi.1 hi.2.1 a.closed_right hp hf hno he
  have hne : ¬Limit.weak (a.turn E) (Lift.up (peg x)) := by
    intro hw
    have hz := (finite_zero hw.2.1.ne' hw.1.2).2
    rw [Lift.affine_up] at hz
    rcases hx.eq_or_lt with e|hy
    · have hr := hw.2.2.2
      rw [Lift.affine_up,←e,show peg 0=0 from rfl,a.turn_trace] at hr
      exact ht.ne' hr
    have hr := h.turn_up E x hy
    simp [spin,hz,wedge] at hr
  let pair := fun w : ℝ × ℝ => (L.F w.1,Lift.up (peg w.2))
  have hc : Continuous pair := (L.cont.comp continuous_fst).prodMk
    (Lift.continuous_up.comp (continuous_snd.prodMk continuous_const))
  obtain ⟨z,T,hz,hp'⟩ := Limit.Inlet.pointed_limit hi.1 hi.2.1 hp a.closed_right hne
    ((hc.tendsto (E,x)).frequently hfreq)
  have hm : peg x∈range (affine ∘ z) := ⟨0,by rw [comp_apply,hp',Lift.affine_up]⟩

  exact hn hu _ hz.projects (h.west hz.projects hx hm).1
theorem enough (hs:s∈w.channel.seen) (hh:∀t∈Icc s z,a.Rises t)
    (hn:∀K,(field (a.turn z)).PeriodicOrbit K → FourCycles.Surrounds K 0→False):w.channel.Works:=by
  have hb:w.channel.seen⊆Icc (0:ℝ) z:=by rintro _ ⟨x,K,h⟩;exact ⟨h.ht.1.le,h.ht.2.le⟩
  have hk:=isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hb isClosed_Icc)
  obtain ⟨E,he,hu⟩:=hk.exists_isGreatest ⟨s,subset_closure hs⟩
  have ht:E∈Icc s z:=⟨hu (subset_closure hs),(closure_minimal hb isClosed_Icc he).2⟩
  obtain ⟨_,_,h⟩:=hs
  exact w.terminal (h.ht.1.trans_le ht.1) (hh E ht) (fun e=>e ▸ hn) ht.2 he (fun _ hv=>hu (subset_closure hv))
end Bank
end Chambers.Twin.Pair