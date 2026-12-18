import DulacBoundary261
import Clock261

/-! The weighted divergence may vanish on the secant through two
weak equilibria. The integrating factor proves strict one-way
crossing even at a tangency to the cut. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Dulac
open FourCycles (wedge)
open Angle (along)

structure SplitCut (f : Coeff) where
  beta : ℝ
  v : Plane
  ne : beta ≠ 0
  sign : ∀ z, phi f beta v z ≤ 0
  strict : ∀ z, z.1.2 ≠ 0 → phi f beta v z < 0
  horizontal : ∀ z, z.1.2 = 0 → (compact f z).1.1 = 0 ∧ (compact f z).2 = 0
  free : ∀ z, saddle f z → cut v z ≠ 0

namespace SplitCut
variable {f : Coeff} (C : SplitCut f) {N : Network f} {z : ℝ → Space} {T : ℝ}
variable {p q : Space} {m : Plane}

include C in
theorem moves (h : Trajectory f z) {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioo a b, (z t).1.2 ≠ 0 := by
  by_contra! hn
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr hab
  have he : (fun s => (z s).1.2) =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    exact hn u hu
  have ha := C.horizontal _ (hn t ht)
  have hy : (compact f (z t)).1.2 = 0 := by
    rw [←(h.Y t).deriv,he.deriv_eq,deriv_const]
  exact h.moving t (Prod.ext (Prod.ext ha.1 hy) ha.2)

include C in
theorem strict_on (h : Trajectory f z) {v : ℝ → ℝ} (hv : Differentiable ℝ v)
    (ha : ∀ t, 0 ≤ deriv v t) (hb : ∀ t, (z t).1.2 ≠ 0 → 0 < deriv v t) : StrictMono v := by
  have hm := monotone_of_deriv_nonneg hv ha
  intro a b hab
  by_contra! hn
  obtain ⟨t,ht,hz⟩ := C.moves h hab
  have he : v =ᶠ[𝓝 t] fun _ => v a := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    exact le_antisymm ((hm hu.2.le).trans hn) (hm hu.1.le)
  have hh := hb _ hz
  rw [he.deriv_eq,deriv_const] at hh
  exact lt_irrefl _ hh

def L (p : Space) := -C.beta * cut C.v p

theorem L_cont : Continuous C.L := by unfold L cut along; fun_prop

theorem rate (h : Trajectory f z) (t : ℝ) :
    HasDerivAt (C.L ∘ z) (C.L (compact f (z t))) t :=
  (cut_rate (h.ode t) C.v).const_mul (-C.beta)

theorem one_way (h : Trajectory f z) {a b : ℝ} (hab : a < b) (ha : 0 ≤ C.L (z a)) :
    0 < C.L (z b) := by
  let k := fun t => tau f (z t)/C.beta + radial f (z t)
  let w := fun t => Real.exp (duration k t)
  have hc : Continuous k := by
    have hz : Continuous z := continuous_iff_continuousAt.mpr fun t => (h.ode t).continuousAt
    unfold k tau radial hom
    fun_prop
  have hd (t) : HasDerivAt (fun t => w t * C.L (z t)) (w t * -phi f C.beta C.v (z t)) t := by
    have he := (duration_deriv hc t).exp.fun_mul (C.rate h t)
    convert! he using 1
    simp only [comp_apply,L,k,w,phi,cross_rate]
    field_simp [C.ne]
    ring
  have hm : StrictMono (fun t => w t*C.L (z t)) := by
    refine C.strict_on h (fun t => (hd t).differentiableAt) (fun t => ?_) (fun t ht => ?_)
    · rw [(hd t).deriv]; exact mul_nonneg (Real.exp_pos _).le (neg_nonneg.mpr (C.sign _))
    · rw [(hd t).deriv]; exact mul_pos (Real.exp_pos _) (neg_pos.mpr (C.strict _ ht))
  exact pos_of_mul_pos_right ((mul_nonneg (Real.exp_pos _).le ha).trans_lt (hm hab)) (Real.exp_pos _).le

theorem sided : N.Sided C.L := by
  apply N.sided_of_order (fun _ _ => C.L_cont.continuousAt)
    (fun _ hp => mul_ne_zero (neg_ne_zero.mpr C.ne) (C.free _ (N.isSaddle hp)))
  exact fun _ _ _ e _ _ h h' => C.one_way e.orbit h h'

theorem same {p q : Space} (h : 0 < C.L p * C.L q) : 0 < cut C.v p * cut C.v q := by
  have he : C.L p * C.L q = C.beta^2 * (cut C.v p * cut C.v q) := by unfold L; ring
  rw [he] at h
  exact pos_of_mul_pos_right h (sq_nonneg _)

theorem network_side {p q : Space} (hp : p ∈ N.support) (hq : q ∈ N.support) :
    0 < cut C.v p * cut C.v q := by
  apply C.same
  rcases C.sided (N:=N) with h|h
  · exact mul_pos (h _ hp) (h _ hq)
  · exact mul_pos_of_neg_of_neg (h _ hp) (h _ hq)

theorem periodic_side (h : ClosedOrbit f z T) (s t : ℝ) :
    0 < cut C.v (z s) * cut C.v (z t) := by
  have up (a b : ℝ) (ha : 0 ≤ C.L (z a)) : 0 < C.L (z b) := by
    obtain ⟨d,hd,he⟩ := h.periodic.exists_mem_Ioc h.pos b a
    rw [he]
    exact C.one_way h.toTrajectory hd.1 ha
  apply C.same
  by_cases ha : ∃ r, 0 ≤ C.L (z r)
  · obtain ⟨r,hr⟩ := ha
    exact mul_pos (up _ _ hr) (up _ _ hr)
  push Not at ha
  exact mul_pos_of_neg_of_neg (ha _) (ha _)

theorem network_mark {m : Plane} (h : N.Pivot m) (hn : N.Interior) {p : Space} (hp : p ∈ N.support) :
    0 < V C.v m * V C.v (affine p) := by
  obtain ⟨u,hu,he⟩ := Certificate.perp C.v
  obtain ⟨q,hq,t,_,he'⟩ := h.ray hu
  have he'' : cut C.v q = q.2 * V C.v m := by
    have hh := congrArg (along C.v) he'
    simp only [Sense.vector,along,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hh
    unfold along at he
    unfold cut V along
    linear_combination hh + t*he
  have hs := C.network_side hq hp
  rw [he'',affine_cut (hn _ hp).ne',mul_mul_mul_comm] at hs
  exact pos_of_mul_pos_right hs (mul_nonneg (hn _ hq).le (hn _ hp).le)

theorem periodic_mark {m : Plane} (h : ClosedOrbit f z T)
    (hm : FourCycles.Surrounds (range (affine ∘ z)) m) (t : ℝ) :
    0 < V C.v m * V C.v (affine (z t)) := by
  obtain ⟨u,hu,he⟩ := Certificate.perp C.v
  obtain ⟨B,hB⟩ := FourCycles.Frame.exists_frame u hu
  let D : FourCycles.Frame := ⟨-B.w,B.v,by
    have e := B.det
    simp only [wedge,Prod.fst_neg,Prod.snd_neg] at *
    linarith⟩
  obtain ⟨k,_,a,ha⟩ := D.surrounds_ray hm 1 (by norm_num)
  have hq : affine (z a) = m + k • u := by
    calc
      _ = D.point (D.x m) (D.y m+1*k) := ha
      _ = D.point (D.x m) (D.y m) + k • D.w := by ext <;> simp [FourCycles.Frame.point] <;> ring
      _ = _ := by rw [D.point_xy,show D.w = u from hB]
  have he' : V C.v (affine (z a)) = V C.v m := by
    rw [hq]
    simp only [V,along,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    unfold along at he
    linear_combination k*he
  have hs := C.periodic_side h a t
  rw [affine_cut (h.interior a).ne',affine_cut (h.interior t).ne',he',mul_mul_mul_comm] at hs
  exact pos_of_mul_pos_right hs (mul_nonneg (h.interior _).le (h.interior _).le)

end SplitCut
end Chambers.Dulac
