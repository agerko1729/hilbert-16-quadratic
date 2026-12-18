import VaultFormula261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Fact.Shape
open Chambers.Affine (sizes)
variable {u : Shape} {b : ℝ}
theorem balance (u : Shape) : u.q*u.E=u.lam+2+u.q*(1+u.D) := by unfold E lam c d;ring
theorem Shelter.lpos (h : u.Shelter) : 0<u.lam := sub_pos.mpr h.upper
theorem Shelter.size (h : u.Shelter) : 0<u.E := by
  have hh : 0<1+u.D := by linarith only [h.right]
  have he := u.balance
  exact pos_of_mul_pos_right (by linarith only [he,h.lpos,mul_pos h.lo hh] : 0<u.q*u.E) h.lo.le
theorem base_iff (u : Shape) : u.s^2<4*u.P ↔ u.E^2<4*u.X := by
  unfold E X
  constructor <;> intro h <;> linarith only [h]
theorem Shelter.force (h : u.Shelter) : 0<u.X := by
  linarith only [(base_iff u).mp h.gap,sq_nonneg u.E]
theorem Shelter.positive (h : u.Shelter) (he : 0<u.score) : 0<u.cubic := by
  apply pos_of_mul_pos_right _ (pow_pos h.freqpos 3).le
  rw [h.net];exact mul_pos h.lo he
theorem Stack.safe (h : u.Stack b) (hr : u.F b∈U) (hs : sizes (u.F b) M=(2,2)) : 0≤u.score := by
  apply nonneg_of_mul_nonneg_right _ h.lo
  rw [←h.toShelter.net]
  exact mul_nonneg (pow_pos h.toShelter.freqpos 3).le (h.sign hr hs)
def liftP (u : Shape) (t : ℝ) := {u with P:=u.P+t}
@[simp] theorem lift0 (u : Shape) : u.liftP 0=u := by simp [liftP]
theorem lift_score (u : Shape) (t : ℝ) :
    (u.liftP t).score=u.score+(u.lam*((1-u.q)*u.D-u.q)-u.c*(1+u.D))*t := by
  unfold score E X lam c d liftP;dsimp only;ring

/-- The starting chamber is open. Increasing the residual constant
    would make a vanishing cubic coefficient strictly negative. -/
theorem Stack.positive (h : u.Stack b) (hr : u.F b∈U) (hs : sizes (u.F b) M=(2,2)) : 0<u.score := by
  rcases (h.safe hr hs).eq_or_lt with hz|hh
  swap; exact hh
  have he : 0<1+u.D := by linarith only [h.right]
  have ht : 0<u.lam*(1+u.D)*u.E := mul_pos (mul_pos h.toShelter.lpos he) h.toShelter.size
  have ha : u.lam*((1-u.q)*u.D-u.q)-u.c*(1+u.D)<0 := by
    unfold score at hz
    exact neg_of_mul_neg_left (by linarith only [hz,ht] :
      (u.lam*((1-u.q)*u.D-u.q)-u.c*(1+u.D))*u.X<0) h.toShelter.force.le
  let f := fun t => (u.liftP t).F b
  have hc : Continuous f := by unfold f F curve liftP d Offset.Raw.make;fun_prop
  have hc' : Tendsto f (𝓝 0) (𝓝 (u.F b)) := by simpa [f] using hc.tendsto 0
  have hp := (hc'.prodMk_nhds (tendsto_const_nhds (x:=M))).eventually (Capture.mark_constant hr (u.top b))
  have h' := (hc'.eventually (open_U.mem_nhds hr)).and hp
  obtain ⟨t,ht,he,h₁⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ),0<t from self_mem_nhdsWithin).and
    (h'.filter_mono nhdsWithin_le_nhds)).exists
  let v := u.liftP t
  have hv : v.Base := ⟨h.lo,h.hi,h.right,h.gap.trans (mul_lt_mul_of_pos_left
    (lt_add_of_pos_right u.P ht) (by norm_num))⟩
  have hw : b^2<v.width := h.fits.trans (mul_lt_mul_of_pos_left (lt_add_of_pos_right u.P ht)
    (mul_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr h.hi)) h.lo) h.right))
  have hc : sizes (v.F b) M=(2,2) := (h₁ (v.top b)).trans hs
  have hw := (stack_of_pair hv hw he hc).safe he hc
  rw [show v=u.liftP t from rfl,lift_score,←hz,zero_add] at hw
  exact ((mul_neg_of_neg_of_pos ha ht).not_ge hw).elim
end Chambers.Fence.Fact.Shape
