import RichAligned261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Rich
open Chambers.Affine Twin Wheel
def mass (P:Base) (r:ℝ):=1+P.d*r+P.b*r^2
def ocean (P:Base) (r:ℝ):Plane:=(1/mass P r,-r/mass P r)
namespace Landing
variable {P:Base} {r:ℝ} (h:Landing P r)
include h
theorem constants : P.a=r^2-P.d*r ∧ P.h=P.d-r*(1+P.b) := by
  have he:=h.gate;unfold cap L at he
  have ht:=h.outer.root;unfold Base.cubic at ht
  exact ⟨by linarith only [he],by linear_combination r*he+ht⟩
theorem weight : 0<mass P r := by
  have hm:mass P r=(1+m P r*r)^2+surplus P r*r^2:=by
    unfold mass surplus u w m
    rw [h.constants.1];ring
  rw [hm]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos h.outer.surplus (sq_pos_of_ne_zero h.outer.slope))
theorem other : vel P.W (ocean P r)=0 := by
  have hk:=h.weight.ne'
  ext <;> simp [ocean,Base.W,SecWeak.S,vel,hom,h.constants.1,h.constants.2] <;> field_simp <;> unfold mass <;>ring
theorem sink : tr P.W (ocean P r)<0 := by
  have hk:=h.weight.ne'
  have he:tr P.W (ocean P r)= -pressure P r/mass P r:=by
    rw [trace,pressure_eq];unfold ocean;dsimp;field_simp;ring
  rw [he];exact div_neg_of_neg_of_pos (neg_neg_of_pos h.outer.amplitude) h.weight
theorem reach {p:Plane} (hz:vel P.W p=0) (hn:p.2≠0) : 1≤Z r p := by
  obtain ⟨j,hj,hk,rfl⟩:=locate hz hn
  have hv(z:ℝ)(he:z^2=1) : 1≤Z r (pole P (eigenRoot P z)) := by
    have hu:=h.touch.nonnegative h.pos h.time h.merit he
    have ha:=h.gate
    unfold cap at ha
    unfold margin at hu
    apply le_of_mul_le_mul_left _ (h.touch.axis h.pos h.time h.merit)
    linarith only [ha,hu]
  rcases root_cases h.pos h.outer.disc.le hj with e|e <;>rw [e] <;>exact hv _ (by norm_num)
theorem mark : 0<det P.W (ocean P r) := by
  have hk:=h.weight.ne'
  have ht:det P.W (ocean P r)=Z r (ocean P r)-1:=by
    simp [det,Base.W,SecWeak.S,h.constants.1,h.constants.2,Z,ocean]
    field_simp;unfold mass;ring
  refine lt_of_le_of_ne ?_ (Ne.symm (h.outer.simple _ h.other))
  rw [ht]
  exact sub_nonneg.mpr (h.reach h.other (div_ne_zero (neg_ne_zero.mpr h.outer.slope) hk))
theorem line (v:View P (ocean P r)) : v.a.μ=0 := by
  have hu: v.M.1.2= -r*v.M.1.1:=by
    have e:=congrArg (fun u:Plane=>r*u.1+u.2) v.right
    have f:=congrArg (fun u:Plane=>r*u.1+u.2) v.left
    simp [act,ocean,div_eq_mul_inv] at e f
    linarith only [e,f]
  have hx:v.M.2.1=r*v.M.2.2:=by
    have hh:=v.pair.derivative (1,0)
    rw [v.right] at hh
    have he:=congrArg (fun M:Matrix2=>M.1.1-r*M.1.2) hh
    simp [jac,Base.W,SecWeak.S,compose,act,Pair.form,hu] at he
    apply mul_left_cancel₀ v.skeleton.good.2.1.ne'
    linarith only [he]
  have he:ang P.W (act v.M (0,1))=0:=by
    simp [act,ang,hom,Base.W,SecWeak.S,hx,h.constants.1,h.constants.2];ring
  rw [v.pair.angular] at he
  have hk:=(mul_eq_zero.mp he).resolve_left v.direct.ne'
  simpa [ang,hom,Pair.form,v.skeleton.good.1.ne'] using hk
end Landing
end Chambers.Sct.Rich