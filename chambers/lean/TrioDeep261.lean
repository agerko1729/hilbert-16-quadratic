import TwinSection261

/-! Parametrize the off-axis positive-index mark by its ordinate. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine
variable (a : Pair) {p : Plane} {x y e t : ℝ}

def A := a.v*(1-a.ρ^2)
def B := a.β+2*a.v*a.μ
def point (y : ℝ) : Plane := (a.ρ+a.μ*y,y)
def charge (y : ℝ) := a.A/y - a.B*a.ρ - a.cross*y
def Deep (y : ℝ) := 0 < y ∧ a.A + a.cross*y^2 < 0

theorem A_pos (h : a.Good) : 0 < a.A := mul_pos h.2.1 (sub_pos.mpr h.2.2)
theorem cross_neg (h : a.Good) (hy : a.A + a.cross*y^2 < 0) : a.cross < 0 :=
  neg_of_mul_neg_left (by linarith only [hy,a.A_pos h]) (sq_nonneg y)

theorem pt_motion (e y : ℝ) :
    vel (a.form e) (a.point y) = (0,a.cross*y^2+(e+a.B*a.ρ)*y-a.A) := by
  rw [a.motion]; ext <;> simp [point,A,B,cross]
  ring

theorem pt_trace (e y : ℝ) :
    tr (a.form e) (a.point y) = e + a.β*a.ρ + (2*a.cross - a.μ*a.B - a.g)*y := by
  simp [tr,form,point,cross,B]; ring

theorem pt_root (hn : y ≠ 0) : vel (a.form e) (a.point y) = 0 ↔ e = a.charge y := by
  rw [a.pt_motion]
  simp only [Prod.ext_iff,Prod.fst_zero,Prod.snd_zero,true_and]
  unfold charge
  constructor
  · intro he; field_simp; linarith only [he]
  intro he; rw [he]; field_simp; ring

theorem pt_index (h : a.Good) (hy : a.Deep y) :
    0 < det (a.form (a.charge y)) (a.point y) := by
  have hv := (a.pt_root hy.1.ne').mpr rfl
  rw [(a.other h hv hy.1.ne').2]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos h.1) hy.2

theorem sink (h : a.Good) (he : |a.β| < e) (hp : p ∈ Zeros.sinks (a.form e)) :
    ∃ y, a.Deep y ∧ e = a.charge y ∧ p = a.point y := by
  obtain ⟨hv,hd,ht⟩ := hp
  have hn : p.2 ≠ 0 := by
    intro hh
    have hx := a.axis h hv hh
    have he' := a.source he hx
    rw [show (p.1,0) = p from Prod.ext rfl hh.symm] at he'
    exact ht.not_gt he'
  obtain ⟨hh,hD⟩ := a.other h hv hn
  let y := p.2
  have heq : p = a.point y := Prod.ext hh rfl
  have hD : a.A+a.cross*y^2 < 0 :=
    neg_of_mul_pos_right (hD ▸ hd) (neg_nonpos.mpr h.1.le)
  have hC := a.cross_neg h hD
  rw [heq] at hv ht
  refine ⟨y,⟨?_,hD⟩,(a.pt_root hn).mp hv,heq⟩
  by_contra! hy
  have ha : 0 < e+a.β*a.ρ := by
    have hr : |a.ρ| ≤ 1 := by nlinarith only [sq_abs a.ρ,h.2.2,abs_nonneg a.ρ]
    have ht := neg_le_abs (a.β*a.ρ)
    rw [abs_mul] at ht
    linarith only [he,ht,mul_le_of_le_one_right (abs_nonneg a.β) hr]
  have hp : 0 < (e+a.B*a.ρ)*y := by
    have hh := congrArg Prod.snd hv
    simp [a.pt_motion] at hh
    linarith only [hh,a.A_pos h,mul_nonpos_of_nonpos_of_nonneg hC.le (sq_nonneg y)]
  have hb := neg_of_mul_pos_left hp hy
  have hq : a.B*a.ρ < 0 := by linarith only [hb,he,abs_nonneg a.β]
  have hm : a.μ*a.ρ < 0 := by
    apply neg_of_mul_neg_right _ h.2.1.le
    unfold B at hb; linarith only [hb,ha]
  have hm' : 0 < a.μ*a.B := by
    apply pos_of_mul_pos_left _ (sq_nonneg a.ρ)
    linarith only [mul_pos_of_neg_of_neg hq hm]
  rw [a.pt_trace] at ht
  have hh : 2*a.cross - a.μ*a.B - a.g < 0 := by linarith only [hC,hm',h.1]
  linarith only [ht,ha,mul_nonneg_of_nonpos_of_nonpos hh.le hy]

theorem lift (h : a.Good) (hy : a.Deep y) (ht : y ≤ t) : a.Deep t := by
  have hC := a.cross_neg h hy.2
  have hh : y^2 ≤ t^2 := by nlinarith only [hy.1,ht]
  exact ⟨hy.1.trans_le ht,by linarith only [hy.2,mul_le_mul_of_nonpos_left hh hC.le]⟩

theorem higher (h : a.Good) (hy : a.Deep y) (ht : y < t) : a.charge y < a.charge t := by
  have hC := a.cross_neg h hy.2
  have h1 := hy.1
  have h2 := hy.1.trans ht
  have hd : 0 < -a.A-a.cross*y*t := by
    linarith only [hy.2,mul_lt_mul_of_neg_left ht (mul_neg_of_neg_of_pos hC h1)]
  have he : (a.charge t-a.charge y)*(t*y) = (t-y)*(-a.A-a.cross*y*t) := by
    unfold charge; field_simp; ring
  exact sub_pos.mp (pos_of_mul_pos_left (he.symm ▸ mul_pos (sub_pos.mpr ht) hd) (mul_pos h2 h1).le)

theorem unique_mark (h : a.Good) (hy : a.Deep y) (hv : vel (a.form (a.charge y)) p = 0)
    (hp : p.2 ≠ 0) (hd : 0 ≤ det (a.form (a.charge y)) p) : p = a.point y := by
  obtain ⟨he,he'⟩ := a.other h hv hp
  have hh : p = a.point p.2 := Prod.ext he rfl
  have hD : a.A+a.cross*p.2^2 ≤ 0 := nonpos_of_mul_nonneg_right (he' ▸ hd) (neg_neg_of_pos h.1)
  have hz := congrArg Prod.snd hv
  rw [hh,a.pt_motion] at hz
  change a.cross*p.2^2+(a.charge y+a.B*a.ρ)*p.2-a.A = 0 at hz
  unfold charge at hz
  field_simp [hy.1.ne'] at hz
  have hfactor : (p.2-y)*(a.cross*p.2*y+a.A) = 0 := by linarith only [hz]
  rcases mul_eq_zero.mp hfactor with hq|hq
  · exact hh.trans (congrArg a.point (sub_eq_zero.mp hq))
  have hC := a.cross_neg h hy.2
  have hp' : 0 < p.2 := pos_of_mul_neg_left (show p.2*(a.cross*y) < 0 by linarith only [hq,a.A_pos h])
    (mul_neg_of_neg_of_pos hC hy.1).le
  have ht : p.2 < y := by
    by_contra! hn
    linarith only [hy.2,hq,mul_le_mul_of_nonpos_left hn (mul_neg_of_neg_of_pos hC hy.1).le]
  linarith only [hD,hq,mul_lt_mul_of_neg_left ht (mul_neg_of_neg_of_pos hC hp')]

end Chambers.Twin.Pair
