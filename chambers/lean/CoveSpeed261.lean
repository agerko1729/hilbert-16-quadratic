import CoveMotion261
import StrandRefAffineMotion261

/-! Physical time in the transformed affine chart
    differs from the mechanical time by a positive
    state-dependent factor. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Cove
open FourCycles
variable {v:Site} {m:Plane} {p:Params} {z:ℝ}
variable {b:Plane} {t:ℝ} {g:ℝ→Plane}
def Z (b m:Plane):=a b*coordY b m/(1-coordX b m)
def G (b m:Plane):=K b/(1-coordX b m)
def scale (b m:Plane):=W b*(1-coordX b m)*(Z b m+b.1)/a b
def left (b m:Plane):=ChamberAffineMotion.X b.1 (K b) (Z b m) (G b m)
def right (b m:Plane):=ChamberAffineMotion.Y b.1 (Z b m) (G b m)
namespace Chart
variable (h:Chart b)
include h
theorem rates (he:HasDerivAt g ((plan b).field.eval (g t)) t):
    HasDerivAt (coordX b ∘ g) (W b*runX b (coordX b (g t)) (coordY b (g t))) t ∧
    HasDerivAt (coordY b ∘ g) (W b*runY b (coordX b (g t)) (coordY b (g t))) t:=by
  let s:=runX b (coordX b (g t)) (coordY b (g t))
  let l:=runY b (coordX b (g t)) (coordY b (g t))
  rw [←h.reconstruct (g t),h.eval] at he
  have hu:HasDerivAt (fun t:ℝ=>(g t).1) (W b^2*u b s l) t:=he.fst
  have hv:HasDerivAt (fun t:ℝ=>(g t).2) (W b*P b*w b s l) t:=he.snd
  have ha:HasDerivAt (U b ∘ g) (W b*u b s l) t:=by
    refine ((hu.add_const _).div_const _).congr_deriv ?_;field_simp [h.wp.ne']
  have hb:HasDerivAt (V b ∘ g) (W b*w b s l) t:=by
    refine ((hv.sub_const _).div_const _).congr_deriv ?_;field_simp [h.pp.ne']
  refine ⟨(((ha.const_mul _).fun_sub (hb.const_mul _)).div_const _).congr_deriv ?_,
    ((ha.fun_add (hb.const_mul _)).div_const _).congr_deriv ?_⟩
  all_goals rw [div_eq_iff h.1.scale.ne',←h.determinant];unfold u w s l;ring
theorem kp:0<K b:=h.key ▸ mul_pos h.ap h.dp
theorem travel (hm:coordX b m<1) (hy:0<m.2): -b.1<Z b m:=by
  have ht:=h.whereY m
  have hi:0<1-coordX b m+r b*coordY b m:=pos_of_mul_pos_right (by linarith only [ht,hy,h.1.width]) h.pp.le
  rw [Z,lt_div_iff₀ (sub_pos.mpr hm)]
  unfold a d
  linarith only [mul_pos (mul_pos h.1.1.1 h.1.2.1) hi,
    mul_pos (mul_pos h.1.1.1 (sub_pos.mpr h.1.2.2)) (sub_pos.mpr hm)]
theorem scaled (hm:coordX b m<1) (hy:0<m.2):0<scale b m:=
  div_pos (mul_pos (mul_pos h.wp (sub_pos.mpr hm)) (by linarith only [h.travel hm hy])) h.ap
theorem aux (hm:coordX b m<1):Z b m*(1-coordX b m)=a b*coordY b m:=
  div_mul_cancel₀ _ (sub_pos.mpr hm).ne'
theorem motion (he:HasDerivAt g ((plan b).field.eval (g t)) t)
    (hm:coordX b (g t)<1) (hy:0<(g t).2):
    HasDerivAt (Z b ∘ g) (scale b (g t)*left b (g t)) t ∧
    HasDerivAt (G b ∘ g) (scale b (g t)*right b (g t)) t:=by
  have ht:=h.rates he
  have hp:=sub_pos.mpr hm
  have hz:0<Z b (g t)+b.1:=by linarith only [h.travel hm hy]
  have ha:=h.ap
  have hk:=h.key
  have he':coordY b (g t)=Z b (g t)*(1-coordX b (g t))/a b:=
    (eq_div_iff ha.ne').mpr (by linarith only [h.aux hm])
  refine ⟨((ht.2.const_mul _).fun_div (ht.1.const_sub _) hp.ne').congr_deriv ?_,
    ((hasDerivAt_const t (K b)).fun_div (ht.1.const_sub _) hp.ne').congr_deriv ?_⟩
  · unfold scale left ChamberAffineMotion.X ChamberAffineSmall.P G runX runY
    change _= _*(_-K b+Z b (g t)^2*(D b+Z b (g t))/(Z b (g t)+b.1))
    simp only [comp_apply]
    rw [he',←h.key]
    field_simp
    unfold a;ring
  unfold scale right ChamberAffineMotion.Y ChamberAffineAct.G G runX
  simp only [comp_apply]
  rw [he'];field_simp;ring
end Chart
end Chambers.Sct.Jump.Shoal.Cove
