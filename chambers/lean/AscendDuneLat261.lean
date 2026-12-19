import AscendDuneBearing261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

variable {u : Site} {z : Space}
variable {N : Network u.emit} {a b : Space} {v : ℝ→Space}
open Function

theorem pole_start {U A B : ℝ→ℝ} (hc : Continuous A) (hd : ∀ t,HasDerivAt U (A t*U t+B t) t)
    (hb : ∀t,B t≤0) {r w : ℝ} (he : Tendsto U atBot (𝓝 r)) (hr : Tendsto A atBot (𝓝 w))
    (hw : r<0 ∨ r=0 ∧ w<0) (t : ℝ) : U t≤0 := by
  by_contra! hn
  have hh (x : ℝ) (hx : x<t) : 0<U x := by
    let V := fun t=>Barrier.scale A t*U t
    have he (s : ℝ) := Barrier.weighted_rate hc (hd s)
    have hf : Antitone V := antitone_of_deriv_nonpos (fun s=>(he s).differentiableAt) (by
      intro s;rw [(he s).deriv];exact mul_nonpos_of_nonneg_of_nonpos (Barrier.scale_pos _ _).le (hb s))
    exact pos_of_mul_pos_right ((mul_pos (Barrier.scale_pos _ _) hn).trans_le (hf hx.le)) (Barrier.scale_pos _ _).le
  rcases hw with hw|⟨rfl,hw⟩
  · exact hw.not_ge (ge_of_tendsto he ((eventually_lt_atBot t).mono fun _ h=>(hh _ h).le))
  obtain ⟨s,hs⟩ := eventually_atBot.mp ((hr.eventually (gt_mem_nhds hw)).and (eventually_lt_atBot t))
  have hv : StrictAntiOn U (Iic s) := by
    apply strictAntiOn_of_deriv_neg (convex_Iic _) (fun x _ => (hd x).continuousAt.continuousWithinAt)
    intro x hx
    obtain ⟨h,h'⟩ := hs x (show x∈Iic s from interior_subset hx)
    rw [(hd x).deriv]
    exact add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos h (hh x h')) (hb x)
  exact (hh s (hs s le_rfl).2).not_ge (ge_of_tendsto he ((eventually_lt_atBot s).mono fun x hx =>
    (hv (show x≤s from hx.le) (show s≤s from le_rfl) hx).le))

theorem pole_stop {U A B : ℝ→ℝ} (hc : Continuous A) (hd : ∀ t,HasDerivAt U (A t*U t+B t) t)
    (hb : ∀t,B t≤0) {r w : ℝ} (he : Tendsto U atTop (𝓝 r)) (hr : Tendsto A atTop (𝓝 w))
    (hw : 0<r ∨ r=0 ∧ 0<w) (t : ℝ) : 0≤U t := by
  let V:=fun t=> -U (-t)
  have hv (t : ℝ) : HasDerivAt V ((-A (-t))*V t+B (-t)) t :=
    (((hd (-t)).comp t (hasDerivAt_neg t)).neg).congr_deriv (by unfold V;ring)
  have hw' : -r<0 ∨ -r=0 ∧ -w<0 := by simpa only [neg_neg_iff_pos,neg_eq_zero] using hw
  have hh := pole_start (A:=fun t=> -A (-t)) (B:=fun t=>B (-t)) (hc.comp continuous_neg).neg hv
    (fun t=>hb _) (he.comp tendsto_neg_atBot_atTop).neg (hr.comp tendsto_neg_atBot_atTop).neg hw' (-t)
  simpa [V] using hh

theorem Canvas.lat (h : Canvas u) (hp : Pure u.emit) (hb : u.b≤0) (e : N.Track a b v)
    (hv : ∀t,0<(v t).2) : ∀t,Y (v t)=0 := by
  have ha := N.isSaddle e.left
  have hc := N.isSaddle e.right
  obtain ⟨hl,hr⟩ := Network.pole_radial e (hp.boundary ha) (hp.boundary hc) hv
  have h₁ : Y a<0 ∨ Y a=0 ∧ rate u a<0 := by
    rcases axes_saddle h ha (hp.boundary ha) with hh|hh
    · exact .inl ((north ha.1 (hp.boundary ha) hh).1.symm.trans_lt hl)
    obtain ⟨hw,ht⟩ := rightward (u:=u) ha.1 (hp.boundary ha) hh
    exact .inr ⟨hh,ht.trans_lt (mul_neg_of_pos_of_neg (sub_pos.mpr h.ver) (hw.symm.trans_lt hl))⟩
  have h₂ : 0<Y b ∨ Y b=0 ∧ 0<rate u b := by
    rcases axes_saddle h hc (hp.boundary hc) with hh|hh
    · exact .inl (hr.trans_eq (north hc.1 (hp.boundary hc) hh).1)
    obtain ⟨hw,ht⟩ := rightward (u:=u) hc.1 (hp.boundary hc) hh
    exact .inr ⟨hh,(mul_pos (sub_pos.mpr h.ver) (hr.trans_eq hw)).trans_eq ht.symm⟩
  have hd := y_rate e.orbit
  have hu : Continuous Y := continuous_fst.snd
  have hs := rate_cont u
  have ht (t : ℝ) := mul_nonpos_of_nonpos_of_nonneg hb (sq_nonneg (v t).2)
  exact fun t=>le_antisymm (pole_start (hs.comp e.orbit.cont) hd ht
      (hu.continuousAt.tendsto.comp e.start) (hs.continuousAt.tendsto.comp e.start) h₁ t)
    (pole_stop (hs.comp e.orbit.cont) hd ht
      (hu.continuousAt.tendsto.comp e.stop) (hs.continuousAt.tendsto.comp e.stop) h₂ t)
end Chambers.Ascend.Dune
