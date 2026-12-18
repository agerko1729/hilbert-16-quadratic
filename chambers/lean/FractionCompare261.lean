import FractionHeight261
open Set Function
noncomputable section
namespace Chambers.Fraction
open FourCycles (DoubleParams)
variable {p : DoubleParams} {x y : ℝ}

def J (p : DoubleParams) (x : ℝ) := x^2*(c p-x)
namespace Shape
variable (h : Shape p)
include h

theorem distances (hx : 0 < x) (ha : x < a p) (hb : a p < y) (hy : y ≤ c p)
    (he : H p x = H p y) : a p-x ≤ y-a p := by
  let u := a p-x
  let v := y-a p
  have hu : 0 < u := sub_pos.mpr ha
  have hv : 0 < v := sub_pos.mpr hb
  by_contra! hp
  have hk : v < u := hp
  let l := fun t => a p-u*t
  let r := fun t => a p+v*t
  let D := fun t => H p (l t)-H p (r t)
  have hr (t : ℝ) (ht : t ∈ Icc 0 1) : 0 < l t ∧ l t ≤ r t ∧ r t ≤ c p := by
    dsimp [l,r]
    have h₁ : u*t ≤ u := by simpa using mul_le_mul_of_nonneg_left ht.2 hu.le
    have h₂ : v*t ≤ v := by simpa using mul_le_mul_of_nonneg_left ht.2 hv.le
    have hh := mul_nonneg hu.le ht.1
    have hg := mul_nonneg hv.le ht.1
    unfold u v at *
    refine ⟨by linarith,by linarith,by linarith⟩
  have hd (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivAt D (t*(u^2*W p (l t)-v^2*W p (r t))) t := by
    obtain ⟨h₁,h₂,h₃⟩ := hr t ht
    have hl : HasDerivAt l (-u) t := by simpa [l] using (((hasDerivAt_id' t).const_mul u).const_sub (a p))
    have hh : HasDerivAt r v t := by simpa [r] using (((hasDerivAt_id' t).const_mul v).const_add (a p))
    have hd := (h.rate ⟨h₁,(h₂.trans h₃).trans_lt h.low⟩).comp t hl
    have hd' := (h.rate ⟨h₁.trans_le h₂,h₃.trans_lt h.low⟩).comp t hh
    apply (hd.sub hd').congr_deriv
    unfold l r; ring
  have hm : StrictMonoOn D (Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro t ht
    have hh := Ioo_subset_Icc_self ht
    obtain ⟨h₁,h₂,h₃⟩ := hr t hh
    have hl := h.decreases.antitoneOn ⟨h₁,h₂.trans h₃⟩ ⟨h₁.trans_le h₂,h₃⟩ h₂
    rw [(hd t hh).deriv]
    exact mul_pos ht.1 (sub_pos.mpr ((mul_lt_mul_of_pos_right
      (by nlinarith : v^2 < u^2) (h.weight ⟨h₁.trans_le h₂,h₃.trans_lt h.low⟩)).trans_le
        (mul_le_mul_of_nonneg_left hl (sq_nonneg u))))
  have ht := hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
  simp [D,l,r,u,v,he] at ht

theorem compared (hx : 0 < x) (ha : x < a p) (hb : a p < y) (he : H p x = H p y) :
    J p y < J p x := by
  rcases le_or_gt y (c p) with hy|hy
  · let u := a p-x
    let v := y-a p
    have hu : 0 < u := sub_pos.mpr ha
    have hv : 0 < v := sub_pos.mpr hb
    have hp : 0 ≤ v-u := sub_nonneg.mpr (h.distances hx ha hb hy he)
    have h₁ : 0 ≤ 5*a p-2*(1+p.k) := sub_nonneg.mpr h.floor
    have h₂ : 0 ≤ 3*a p-c p := by unfold c; linarith only [h.floor,h.pos]
    have h₃ : 0 < u^2-u*v+v^2 := by nlinarith only [sq_nonneg (u-v),mul_pos hu hv]
    have hh : J p x-J p y =
        (u+v)*(a p*(5*a p-2*(1+p.k))+(3*a p-c p)*(v-u)+(u^2-u*v+v^2)) := by
      unfold J u v c; ring
    apply sub_pos.mp
    rw [hh]
    have := hx.trans ha
    positivity
  unfold J
  exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hy.le)).trans_lt
    (mul_pos (sq_pos_of_pos hx) (sub_pos.mpr (ha.trans h.mid)))

theorem slope {t : ℝ} (ht : 0 < t) (hn : t ≠ 1) :
    p.slope t = p.γ - p.V*a p*J p (z p t) := by
  have hK : 1-p.K ≠ 0 := by linarith [h.opp.1]
  have hv := (sub_pos.mpr (h.toShape.away ht)).ne'
  have hL : p.L = -p.V*p.b p.K 1 := by linarith only [h.crit]
  rw [DoubleParams.slope,DoubleParams.B,h.zero,zero_mul,add_zero,hL]
  unfold J c a z DoubleParams.b DoubleParams.A DoubleParams.k
  field_simp
  ring

theorem strict (hx : 0 < x) (hl : x < 1) (hr : 1 < y) (he : p.F x = p.F y) :
    0 < p.V*(p.slope y-p.slope x) := by
  have hp := zero_lt_one.trans hr
  have h₁ : z p x < a p := h.order hx hl
  have h₂ : a p < z p y := h.order zero_lt_one hr
  have h₃ : H p (z p x) = H p (z p y) := by rw [H,H,h.back hx,h.back hp,he]
  have hh := h.compared (h.range hx).1 h₁ h₂ h₃
  have heq : p.V*(p.slope y-p.slope x) = p.V^2*a p*(J p (z p x)-J p (z p y)) := by
    rw [h.slope hx hl.ne,h.slope hp hr.ne']; ring
  rw [heq]
  exact mul_pos (mul_pos (sq_pos_of_ne_zero h.residue) ((h.range hx).1.trans h₁)) (sub_pos.mpr hh)

end Shape
end Chambers.Fraction
