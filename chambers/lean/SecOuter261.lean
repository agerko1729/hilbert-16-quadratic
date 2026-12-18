import WheelRobust261

/-! Strict outward guards and their backward trapping annulus. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Lift
variable {f g k : Coeff} {H K G : Set Plane} {p : Plane} {t : ℝ}

def Beyond (f g : Coeff) (K : Set Plane) :=
  ∀ p ∈ rim K, 0 < wedge (vel f p) (vel g p)

theorem Beyond.exits (h : Beyond f g K) : Exits f g K := fun p hp => .inl (h p hp)

theorem Beyond.near (h : Beyond f g K) (hg : Guard g K) : ∀ᶠ F in 𝓝 f, Beyond F g K := by
  apply hg.compact_rim.eventually_forall_of_forall_eventually
  intro p hp
  have hc : Continuous (fun v : Coeff × Plane => wedge (vel v.1 v.2) (vel g v.2)) := by
    unfold wedge vel hom;fun_prop
  exact hc.continuousAt.eventually_const_lt (h p hp)

theorem Turns.beyond (h : Turns f g) (he : RegularRim g K) : Beyond f g K :=
  fun p hp => (h p).resolve_left fun hh => he _ hp hh.2

theorem Turns.out_push (h : Turns f g) (hf : Guard g K) (he : RegularRim g K) : RadialPush f K := by
  intro p hp hn s hv
  have hr := he.strict hf hp hn
  have hw := (h p).resolve_left fun hh => spin_move hr hh.2
  rw [hv,wedge_scale₁] at hw
  exact pos_of_mul_pos_left hw hr.le

def outwardRay (g : Coeff) (p : Plane) (s : ℝ) :=
  wedge p (rayRate g p s) ≠ 0 ∨ 0<ratio p (rayRate g p s)

theorem RadialPush.ray (h : RadialPush g K) (hf : Guard f K) (hr : Rotor g) (hp : p ∈ rim K)
    (ht : t ∈ Icc 0 1) : outwardRay g p t := by
  have hn := hf.nonzero hp.1
  rcases ht.1.eq_or_lt with rfl|hs
  · left; simpa [rayRate,initial] using (hr.rot _ hn).ne'
  by_cases he : wedge p (rayRate g p t)=0
  swap; exact .inl he
  right
  have hh : t • p ∈ closure (inner K) := by
    rcases ht.2.eq_or_lt with rfl|ht
    · simpa using Guard.rim_closure hp
    exact subset_closure (rim_inner hp ⟨hs.le,ht⟩)
  apply h _ hh (smul_ne_zero hs.ne' hn)
  rw [velocity_rate hr.base,smul_comm]
  exact congrArg (t • ·) (ratio_eq hn he)

theorem RadialPush.near (h : RadialPush g K) (hf : Guard f K) (hr : Rotor g) :
    ∀ᶠ G in 𝓝 g, vel G 0=0 → RadialPush G K := by
  have he : ∀ᶠ G in 𝓝 g, ∀ p ∈ rim K ×ˢ Icc (0:ℝ) 1, outwardRay G p.1 p.2 := by
    apply (hf.compact_rim.prod isCompact_Icc).eventually_forall_of_forall_eventually
    rintro ⟨p,t⟩ ⟨hp,ht⟩
    have hc : Continuous (fun w : Coeff × Plane × ℝ => rayRate w.1 w.2.1 w.2.2) := by
      unfold rayRate act jac hom;fun_prop
    have hv : Continuous (fun w : Coeff × Plane × ℝ => w.2.1) := continuous_snd.fst
    rcases h.ray hf hr hp ht with ha|ha
    · have h₁ : Continuous (fun w : Coeff × Plane × ℝ => wedge w.2.1 (rayRate w.1 w.2.1 w.2.2)) :=
        (hv.fst.mul hc.snd).sub (hv.snd.mul hc.fst)
      exact ((h₁.continuousAt (x:=(g,p,t))).eventually_ne ha).mono fun _ h => .inl h
    have h₂ := (ratio_cont (w:=rayRate g p t) (hf.nonzero hp.1)).comp (f:=fun w : Coeff × Plane × ℝ => (w.2.1,rayRate w.1 w.2.1 w.2.2)) (x:=(g,p,t))
      ((hv.prodMk hc).continuousAt (x:=(g,p,t)))
    exact (h₂.eventually_const_lt ha).mono fun _ h => .inr h
  filter_upwards [he] with G he hG q hq hn r hv
  obtain ⟨p,hp,t,ht,rfl⟩ := hf.chord hq hn
  have hx := he (p,t) ⟨hp,ht.1.le,ht.2⟩
  rw [velocity_rate hG,smul_comm r t] at hv
  have hv' : rayRate G p t=r • p := smul_right_injective Plane ht.1.ne' hv
  change wedge p (rayRate G p t) ≠ 0 ∨ 0<ratio p (rayRate G p t) at hx
  rw [hv',ratio_scale (hf.nonzero hp.1),wedge_scale₂,wedge_fixed,mul_zero] at hx
  exact hx.resolve_left fun hh => hh rfl

namespace Guard
variable (h : Guard g K) (hr : Rotor f)
include h hr

theorem exited (he : Exits f g K) (hg : (field f).PeriodicOrbit G)
    (hs : G ⊆ closure (inner K)) : G ⊆ inner K := by
  obtain ⟨z,T,hz,hG⟩ := Lift.of_periodic hg
  rw [←lift_eq hG] at hs ⊢
  rintro _ ⟨t,rfl⟩
  rcases h.closure_cases (hs (mem_range_self t)) with hc|hc
  · exact hc
  obtain ⟨u,hu⟩ := (h.exit_future hr hz.toTrajectory (hz.interior t) hc he).exists
  exact (hu (hs (mem_range_self u))).elim

theorem push_shell (b : Guard k H) (he : Exits f g K) (hp : RadialPush f K) (hi : Enters f k H)
    (hf : (zeros f).Finite) {q : Plane} (hm : q ∈ inner K) (ho : q ∉ inner H) (ha : 0 < spin f q) :
    ∃ G, (field f).PeriodicOrbit G ∧ G ⊆ inner K ∧ G ⊆ (inner H)ᶜ ∧ FourCycles.Surrounds G 0 := by
  let S := (closure (inner K) ∩ (inner H)ᶜ) ∩ {p | 0 ≤ spin f p}
  have hs : Box f S := ⟨hr,(h.compact_inner.inter_right (inner_open b.finiteSize.isClosed).isClosed_compl).inter_right
    (isClosed_le continuous_const (spin_cont f)),fun _ hx he =>
      hx.1.2 ((hp.sole hx.1.1 he).symm ▸ b.origin),fun _ h => h.2⟩
  obtain ⟨z,hz,hz'⟩ := Solution.complete f (up_disk q)
  have hw : 0 < (z 0).2 := by rw [hz];exact up_pos _
  have hh : affine (z 0)=q := by rw [hz,affine_up]
  have hn : compact f (z 0) ≠ 0 := fun he => spin_move ha (hh ▸ (finite_zero hw.ne' he).2)
  have hT := hz'.trajectory hn
  have hk (t : ℝ) (ht : t≤0) := subset_closure (h.run_exit hr hT he hw (hh.symm ▸ hm) ht)
  have hu (t : ℝ) (ht : t≤0) : affine (z t) ∈ S := by
    refine ⟨⟨hk t ht,fun he => ho ?_⟩,(hp.speed hr hT hw (hh.symm ▸ ha) hk ht).le⟩
    rw [←hh]
    exact b.run_enter hr hT hi (hT.height_pos hw t) he ht
  obtain ⟨G,hg,hG⟩ := hs.backward hf hT hw hu
  exact ⟨G,hg,h.exited hr he hg (fun _ hx => (hG hx).1.1),fun _ hx => (hG hx).1.2,h.center (fun _ hx => (hG hx).1.1) hg
    fun _ ht => hp.sole (subset_closure ht)⟩

end Guard
end Chambers.Wheel
