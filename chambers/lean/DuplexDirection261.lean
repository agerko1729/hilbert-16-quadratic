import DuplexTrain261
import DuplexPortShape261

/-! Tangential variation on the attracting part of the sheet.
At a neutral external ray the effective pressure is exactly
minus the first focal score divided by one plus the radius. -/
open Set
noncomputable section
namespace Chambers.Fence.Port
open FourCycles (Params)
open FourCycles.Variation (b₀ lam)
open Ascend (Y bias score base gapD)
open Ascend.Motion (col)
variable {p : Params}

def slopeE (p : Params) := p.direction.e/p.direction.A
def tangent (p : Params) : Ascend.Base := (1,slopeE p,-2*p.C*p.A-p.e-p.A*slopeE p)
def residual (p : Params) := (-2*p.C*p.A-p.e)*p.direction.A-p.A*p.direction.e-p.direction.j

theorem Wall.identity (h : Wall p) : b₀ p+residual p= -score p/(1+p.A) := by
  have ha := h.bay.A.ne'
  have hb := (add_pos zero_lt_one h.bay.A).ne'
  have hk : 1-p.q≠0 := h.bay.k.ne'
  have ht := h.bay.range.2.2.2
  unfold b₀ lam residual Params.direction
  rw [←h.focus.ceiling_eq]
  unfold Ascend.ceiling
  rw [p.interpolate_e h.bay.A ht,h.focus.pole]
  dsimp [score,Params.θ,Params.k,Params.t]
  generalize hx : 1+2*p.q=t at ht ⊢
  field_simp
  rw [←hx]
  ring

theorem Wall.split (h : Wall p) (hv : p.direction.A≠0) :
    p.direction.A • ((0,tangent p) : Ascend.Point)=Y p+residual p • bias := by
  unfold Y tangent bias residual
  rw [h.root]
  ext <;> simp [slopeE] <;> field_simp <;> ring

theorem Wall.forward (h : Wall p) (hn : Port.first p<0) (hv : 0<p.direction.A) : Forward p (tangent p) := by
  intro x hx a ha hs
  have he := congrArg (fderiv ℝ (gapD p a) (x,base p)) (h.split hv.ne')
  simp only [map_add,map_smul,smul_eq_mul] at he
  change p.direction.A*col _ _ _=col _ _ _ + residual p*col _ _ _ at he
  rw [Ratio.effect h.bay h.root ha hs hx,←add_mul,h.identity] at he
  exact pos_of_mul_pos_right (he.symm ▸ mul_pos (div_pos (neg_pos.mpr (h.lt.mp hn))
    (add_pos zero_lt_one h.bay.A)) (Ratio.bias h.bay ha hs hx)) hv.le

def roof (p : Params) := (4-2*p.q)/(1+2*p.q)
def flow (p : Params) (x : ℝ) := 1+p.q-p.k*x
theorem roof_eq (h : Two.Bay p) : FourCycles.One.largeRadius p=roof p := by
  have hq := h.q
  change 2*(1+2*((1-p.q)/p.q))/(3+(1-p.q)/p.q)=_
  rw [show 3+(1-p.q)/p.q=(1+2*p.q)/p.q by field_simp;ring]
  unfold roof;field_simp;ring
theorem roof_pos (h : Two.Bay p) : 0<roof p :=
  div_pos (by linarith only [h.lt]) (by linarith only [h.q])
theorem roof_index (hq : 1/3<p.q) : p.k<p.q*roof p := by
  unfold roof Params.k
  rw [←mul_div_assoc,lt_div_iff₀ (by linarith : 0<1+2*p.q)]
  linarith only [hq]
theorem flow_pos (h : Two.Bay p) (hq : 1/3<p.q) {x : ℝ} (hx : x≤roof p) : 0<flow p x := by
  have ht : p.k*roof p<1+p.q := by
    unfold roof Params.k
    rw [←mul_div_assoc,div_lt_iff₀ (by linarith : 0<1+2*p.q)]
    linarith only [hq]
  exact sub_pos.mpr ((mul_le_mul_of_nonneg_left hx h.k.le).trans_lt ht)
theorem Wall.before (h : Wall p) (hz : score p=0) (ht : p.A<roof p) : Ready p := by
  have h₁ := h.eq.mpr hz
  apply h.second h₁
  apply h.focus.second h₁
  unfold roof at ht
  rw [lt_div_iff₀ (by linarith only [h.bay.q] : 0<1+2*p.q)] at ht
  unfold Ascend.Focused.strength
  linarith only [ht]
end Chambers.Fence.Port