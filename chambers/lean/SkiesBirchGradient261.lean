import SkiesBirchEmber261
/-! The variations of AscendValeRates261 restricted to ordinary
weak foci on the smaller-angle side. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale.Birch
open Skies.Median.Haven.Birch (Cool)
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

open Shelf (grade red rate)
open ChamberWeakBound (X label)
theorem exchange (h : Cool p) : red p p.A p.e=p.β := by
  unfold red
  rw [p.interpolate_e h.range.1 h.bank.ne',h.pole]
  ring
theorem grade_eq (h : Cool p) : grade p = (qsign p)*p.β+p.k*(1+p.A)^2*p.θ := h.grade
theorem rate_eq (h : Cool p) :
    Shelf.rate p= -(2*p.C*p.A+p.e)*p.direction.A-p.A*p.direction.e := by
  have ha := h.pos
  have hq := h.bank
  have hk := h.k_pos
  have hs : 1-p.q≠0 := hk.ne'
  simp only [Shelf.rate,grade,Shelf.power,red,Bautin.Sky.Press.V,Params.direction,FourCycles.Variation.b₀,
    FourCycles.Variation.lam,←h.ceiling,Ascend.ceiling,Params.t,Params.θ,Params.k]
  field_simp;ring

theorem red_rate (h : Cool p) :
    -(p.C+(1+p.q)*p.t^2)*p.direction.A-p.direction.e= -p.k*p.θ-p.β/(1+p.A) := by
  have ha := h.pos
  have hq := h.bank
  have hk : 1-p.q≠0 := h.k_pos.ne'
  rw [←exchange h]
  unfold red Params.direction Params.θ Params.k Params.t
  field_simp;ring

theorem drift_eq (h : Cool p) {i : ℝ} (hi : 0 ≤ i) :
    -(p.C+(1+p.q)*p.t^2)*(wind p i).1-(wind p i).2.1=drift p i := by
  rw [show -(p.C+(1+p.q)*p.t^2)*(wind p i).1-(wind p i).2.1=
    -(-(p.C+(1+p.q)*p.t^2)*p.direction.A-p.direction.e)-press p i by unfold wind;ring,red_rate h]
  have ha := h.pos
  unfold drift press
  rw [grade_eq h]
  field_simp
  unfold qsign Params.k;ring

theorem surge_eq (h : Cool p) {i : ℝ} (hi : 0 ≤ i) :
    (p.q*p.β+2*p.k*(1+p.A)*p.θ)*(wind p i).1+(qsign p)*drift p i=surge p i := by
  have ha := h.pos
  rw [wind_A]
  unfold surge drift press
  rw [grade_eq h]
  field_simp
  unfold X qsign Focused.strength Params.k;ring

theorem grade_D (h : Cool p) {i : ℝ} (hi : 0 ≤ i) :
    HasDerivAt (fun s => grade (move p (wind p i) s)) (surge p i) 0 := by
  let d := wind p i
  have h₁ := travel_A p d
  have h₂ := red_D p d
  rw [drift_eq h hi] at h₂
  have he := ((((h₁.const_mul p.q).sub_const p.k).fun_mul h₂).fun_add
    ((((h₁.const_add 1).pow 2).const_mul p.k).mul_const p.θ))
  apply he.congr_deriv
  simp only [stay,exchange h]
  rw [←surge_eq h hi]
  unfold qsign d;ring


theorem tangent (h:Cool p) (i:ℝ):Tangent p (wind p i):=by
  unfold Tangent wind
  rw [rate_eq h];ring
theorem grade_rev (h:Cool p) {i:ℝ} (hi:0 ≤ i):
    HasDerivAt (fun t=>grade (move p (-wind p i) t)) (-surge p i) 0:=by
  simpa only [Function.comp_def,mul_neg_one,←reverse] using
    ((grade_D h hi).comp_of_eq (0:ℝ) (hasDerivAt_neg 0) (neg_zero).symm)
end Chambers.Ascend.Basin.Vale.Birch