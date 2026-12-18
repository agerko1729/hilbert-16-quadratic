import SecFace261

/-! Every wall point contracts toward zero over the
same angular parameters while retaining its strict gap. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecPair.Face
open Base
variable {k u r s : ℝ} {P : Base}

theorem Inside.top (h : Inside k u) : 0<A k u 0 := by
  apply pos_of_mul_pos_right _ h.det.le
  rw [a_eq h.det.ne']
  simpa using mul_pos h.upos (sub_pos.mpr h.a)

theorem Inside.floor (h : Inside k u) : 0<V k u 0 := by
  apply pos_of_mul_pos_right _ h.det.le
  rw [v_eq h.det.ne']
  linarith only [h.v]

theorem Inside.base (h : Inside k u) : (G k u 0).Valid := by
  refine ⟨?_,?_⟩
  · simpa [G,Base.x,Base.u] using mul_pos (by norm_num : (0:ℝ)<4) h.upos
  rw [radial,mixed]
  exact ⟨h.top,by simpa [G,Base.v] using mul_pos (mul_pos (by norm_num : (0:ℝ)<4) h.top) h.floor⟩

theorem affine (k u r t : ℝ) : A k u (t*r)=(1-t^2)*A k u 0+t^2*A k u r := by unfold A V;ring

theorem Inside.shrink (h : Inside k u) (w : (G k u r).Valid) (hs : s∈Ioc (0:ℝ) 1) :
    (G k u (s*r)).Valid := by
  have hh : 0<s^2 := sq_pos_of_pos hs.1
  have hl : s^2≤1 := by nlinarith only [hs.1,hs.2]
  have hu := w.1
  have hv := w.2
  rw [radial,mixed] at hv
  have hs' : s^2*A k u r ≤ A k u (s*r) := by
    rw [affine]
    exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hl) h.top.le)
  have h₁ := (mul_pos hh hv.1).trans_le hs'
  have h₂ : V k u r≤V k u (s*r) := by
    unfold V
    apply div_le_div_of_nonneg_right _ h.det.le
    apply sub_le_sub_left
    apply mul_le_mul_of_nonneg_left _ (mul_pos h.kpos h.upos).le
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) hl
  constructor
  · change (-k*r)^2<4*u at hu
    change (-k*(s*r))^2<4*u
    rw [show (-k*(s*r))^2=s^2*(-k*r)^2 by ring]
    exact (mul_le_of_le_one_left (sq_nonneg _) hl).trans_lt hu
  rw [radial,mixed]
  refine ⟨h₁,?_⟩
  change ((1-k-u)*(s*r))^2<4*A k u (s*r)*V k u (s*r)
  have hi : ((1-k-u)*r)^2<4*A k u r*V k u r := hv.2
  have hh' := mul_le_mul hs' h₂ hv.bpos.le h₁.le
  linarith only [mul_lt_mul_of_pos_left hi hh,hh']

theorem continuousG {X : Type*} [TopologicalSpace X] {U K R : X → ℝ} {x : X}
    (hu : ContinuousAt U x) (hk : ContinuousAt K x) (hr : ContinuousAt R x)
    (hs : 0<D (K x) (U x)) : ContinuousAt (fun z => G (K z) (U z) (R z)) x := by
  have hn := hs.ne'
  unfold G V D at *
  fun_prop (disch:=assumption)

end Chambers.SecPair.Face
