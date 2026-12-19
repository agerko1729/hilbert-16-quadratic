import InletLap261

/-! A signed primitive for the shear and restoring variations.
    The integrating factor is regular throughout the marked half-plane. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Hit
open MeasureTheory
variable {q B C d T :ℝ} {z:ℝ→Plane}
open Rectangle (R)
def height (p:Plane):=1+p.2
def drag (q B t Y:ℝ):=(1+2*q)-B+(B+t)*Y-(1+2*q)/Y
theorem vertical (p:Plane): (vel (R q B C d t) p).2=1-(1-p.1)*height p:=by simp [vel,hom,R,height];ring
theorem up (x:ℝ):((field (R q B C d t)).eval (peg x)).2=x:=by rw [field_eval,vertical];simp [peg,height]
theorem trace (hp:0<height p):
    tr (R q B C d t) p=(1+2*q)*(vel (R q B C d t) p).2/height p+drag q B t (height p):=by
  rw [vertical];simp [tr,R,drag]
  field_simp [hp.ne'];unfold height;ring
namespace Lap
variable (h:Lap (R q B C d t) x T z)
include h
theorem rate (hs:s∈Icc 0 T):HasDerivAt (height ∘ z) (vel (R q B C d t) (z s)).2 s:=by
  rw [←field_eval]
  exact (h.ode s hs).snd.const_add 1
theorem above (hs:s∈Icc 0 T):0<height (z s):=by
  have he:0<height (z 0):=by simp [height,h.start,peg]
  rcases hs.1.eq_or_lt with rfl|hs'
  · exact he
  apply FourCycles.Excursion.upcross (f:=height ∘ z) hs' (fun r hr=>(h.rate ⟨hr.1,hr.2.trans hs.2⟩).differentiableAt) _ he.le
  intro a ha he
  rw [(h.rate ⟨ha.1,ha.2.trans hs.2⟩).deriv,vertical,show height (z a)=0 from he];simp
theorem moving (hx:0<x) (a:ℝ):∃s∈Icc 0 T,height (z s)≠a:=by
  by_contra! he
  have hh:0∈Icc 0 T:=⟨le_rfl,h.pos.le⟩
  have hv:=((h.rate hh).hasDerivWithinAt (s:=Icc 0 T)).derivWithin (uniqueDiffOn_Icc h.pos _ hh)
  have hm:HasDerivWithinAt (height ∘ z) 0 (Icc 0 T) 0:=
    (hasDerivWithinAt_const 0 (Icc 0 T) a).congr he (he 0 hh)
  rw [hm.derivWithin (uniqueDiffOn_Icc h.pos _ hh),h.start,←field_eval,up] at hv
  exact hx.ne hv
end Lap
def density (P:ℝ) (ρ:ℝ→ℝ) (s:ℝ):=ρ s/s^P
def prim (P a:ℝ) (ρ:ℝ→ℝ) (Y:ℝ):=Y^P*∫s in a..Y,density P ρ s
structure Weight (ρ:ℝ→ℝ):Prop where
  cont:Continuous ρ
  nonneg:∀s,0≤ρ s
  pos:∀s,s≠1 → 0<ρ s
namespace Weight
variable {ρ:ℝ→ℝ} (h:Weight ρ) {a Y P:ℝ}
include h
theorem smooth (hx:0<x):ContinuousAt (density P ρ) x:=
  h.cont.continuousAt.div (continuousAt_id.rpow_const (.inl hx.ne')) (Real.rpow_pos_of_pos hx P).ne'
theorem ray (ha:0<a) (hY:0<Y):HasDerivAt (prim P a ρ) (ρ Y+P*prim P a ρ Y/Y) Y:=by
  have hc:ContinuousOn (density P ρ) (uIcc a Y):=fun _ hx=>(h.smooth ((lt_min ha hY).trans_le hx.1)).continuousWithinAt
  have hm:=ContinuousAt.stronglyMeasurableAtFilter (μ:=volume) isOpen_Ioi (fun _ hs=>h.smooth (P:=P) hs) Y hY
  have hd:=intervalIntegral.integral_hasDerivAt_right hc.intervalIntegrable hm (h.smooth hY)
  have hP:=Real.rpow_pos_of_pos hY P
  apply ((Real.hasDerivAt_rpow_const (p:=P) (.inl hY.ne')).fun_mul hd).congr_deriv
  rw [Real.rpow_sub hY,Real.rpow_one]
  unfold prim
  rw [density]
  field_simp;ring
theorem integral (ha:0<a) (hY:a<Y):0<∫s in a..Y,density P ρ s:=by
  have hc:ContinuousOn (density P ρ) (Icc a Y):=fun _ hx=>(h.smooth (ha.trans_le hx.1)).continuousWithinAt
  apply intervalIntegral.integral_pos hY hc
  · intro s hs;exact div_nonneg (h.nonneg s) (Real.rpow_pos_of_pos (ha.trans hs.1) P).le
  by_cases hn:a=1
  · exact ⟨Y,⟨hY.le,le_rfl⟩,div_pos (h.pos _ (hn ▸ hY.ne')) (Real.rpow_pos_of_pos (ha.trans hY) P)⟩
  exact ⟨a,⟨le_rfl,hY.le⟩,div_pos (h.pos _ hn) (Real.rpow_pos_of_pos ha P)⟩
theorem mark (ha:0<a) (hY:0<Y) (hne:Y≠a):0<(Y-a)*prim P a ρ Y:=by
  unfold prim
  rcases lt_or_gt_of_ne hne with ht|ht
  · rw [intervalIntegral.integral_symm]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr ht) (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hY _) (neg_neg_of_pos (h.integral hY ht)))
  exact mul_pos (sub_pos.mpr ht) (mul_pos (Real.rpow_pos_of_pos hY _) (h.integral ha ht))
end Weight
end Hit

end Chambers.Sct.Inlet
