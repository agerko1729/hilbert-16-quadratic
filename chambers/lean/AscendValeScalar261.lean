import AscendValePond261
import AscendValeOutflow261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

open Scalar (Phi Q T flow)
variable {i u : ℝ}

/-- Horizontal shifts on the weak sheet allow a smooth pointwise outward pressure.
The integrating factor makes the additional scalar vanish both at the
trace section and at the upper saddle. -/
theorem pressure_scalar (h : Mark p) (hq : 0<p.q) (hi : 0 ≤ i) (hu : p.A<u) (hr : p.R u=0) :
    ∃ U : Plane→ℝ, ∃ b : ℝ→ℝ, U (p.xNull u,u)=0 ∧ b p.A=0 ∧ b u=0 ∧ deriv b u<0 ∧
      (∀ y,0<y→y<u→y≠p.A→0<b y) ∧ (∀ y,0<y→ContDiffAt ℝ 2 b y) ∧
      ∀ z : Plane,0<z.2→ContDiffAt ℝ 2 U z ∧
        (z.2+i)*(p.field.eval z).2+fderiv ℝ U z (p.field.eval z)-p.field.trace z*U z=b z.2 := by
  have hh := h.toArea.pos
  have hu' := hh.trans hu
  obtain ⟨L,V,hA,hU,hD,hl,ht,hV⟩ := Scalar.pond hh hu hi (fun _ hy=>Scalar.T_C hy)
    (Scalar.start h hq) (Scalar.ratio_mono h hq) (1+2*p.q)
  let b := fun y => -p.h y*V y
  have hs (y : ℝ) (hy : 0<y) : ContDiffAt ℝ 2 p.h y := by unfold Params.h;fun_prop (disch:=positivity)
  have hd : deriv b u= -p.h u*deriv V u := by
    have he := ((hs u hu').differentiableAt (by norm_num)).hasDerivAt.neg.mul (hV u hu').2.differentiableAt.hasDerivAt
    change deriv (-p.h*V) u=_
    rw [he.deriv,hU,mul_zero,zero_add];rfl
  have hpos (y : ℝ) (hy : p.A<y) : 0<p.h y := by
    have hv := hh.trans hy
    unfold Params.h;positivity
  let U := flow p L V
  refine ⟨U,b,?_,by simp [b,hA],by simp [b,hU],?_,?_,?_,?_⟩
  · simp [U,Scalar.flow,Scalar.null h hq hu' hu hr,hU]
  · rw [hd];exact mul_neg_of_neg_of_pos (neg_neg_of_pos (hpos u hu)) hD
  · intro y hy hy' hn
    rcases hn.lt_or_gt with hg|hg
    · have he : p.h y<0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hg) (add_pos zero_lt_one hy)) hy
      exact mul_pos (neg_pos.mpr he) (hl y ⟨hy,hg⟩)
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (hpos y hg)) (ht y ⟨hg,hy'⟩)
  · intro y hy;exact (hs y hy).neg.mul (hV y hy).1
  intro z hz
  have he : ContDiffAt ℝ 2 U z :=
    (contDiffAt_const.mul (Scalar.Phi_C hz)).add ((hV _ hz).1.comp z contDiffAt_snd)
  refine ⟨he,?_⟩
  let a := fun t : ℝ=> z+t • p.field.eval z
  have h0 : a 0=z := by simp [a]
  have ha : HasDerivAt a (p.field.eval (a 0)) 0 := by
    simpa only [h0,one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (p.field.eval z)).const_add z
  have hd := Scalar.flow_D h hq ha (h0.symm ▸ hz) (hV _ (h0.symm ▸ hz)).2
  rw [←h0] at he
  have hw := ((he.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 ha).unique hd
  rw [h0,Scalar.Q_eval] at hw
  unfold b U
  unfold U at hw
  linarith only [hw]
end Chambers.Ascend.Basin.Vale
