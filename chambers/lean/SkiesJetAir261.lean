import SkiesJetCapture261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Jet.Table
open Chambers.Affine Wheel Sct Sct.Cut Sct.Hold
variable (P:Table)
theorem valueL (h:P.Aligned):
    P.z*P.L=P.H*(1-P.k*P.z-P.d*P.y-(2+P.p*P.z)*P.y^2)-P.z:=by
  have he : P.z*P.L=P.H*(1-P.k*P.z-(P.z/P.c-P.z/P.a))-P.z:=by
    unfold L V S z k;field_simp [P.bpos.ne',P.apos.ne',P.cpos.ne',P.big.ne']
    unfold b;ring
  rw [he,P.mixed h];ring
theorem weightL (h:P.Aligned):P.sec.first=P.r*(1-P.z)*P.y*(1+P.y^2)*(P.z*P.L):=by
  have hd:P.d=P.y*P.r*((1-P.z)*P.H-P.z):=by
    unfold d z H b;field_simp [P.big.ne'];ring
  rw [P.valueL h];unfold Base.first SecWeak.ell sec pres Base.a Base.b Base.h Base.d Zeta
  rw [hd];unfold k r;ring
theorem merit (h:P.Aligned) (hv:P.L<0):P.sec.first<0:=by
  rw [P.weightL h,P.ze']
  have:=P.rpos;have:=P.big;have:=P.yp
  exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg P.zp hv)
theorem turns (h:P.Aligned) (ho:P.Opened) {c:ℝ} (hc:eigen P.sec c):P.sec.cubic c≠0:=by
  obtain ⟨_,_,_,_,hs,hp⟩:=colors P.sp
  have he:(c-Cut.lo P.sec)*(c-Cut.hi P.sec)=0:=by
    unfold eigen at hc;linear_combination hc-c*hs+hp
  rcases mul_eq_zero.mp he with hl|hr
  · exact ((P.poles h ho).1 _ (sub_eq_zero.mp hl).le).ne
  exact ((P.poles h ho).2 _ (sub_eq_zero.mp hr).ge).ne'
theorem cutaway (h:P.Aligned) (ho:P.Opened) : Sectorial P.sec:=by
  refine ⟨P.sp,fun _=>P.turns h ho,?_⟩
  intro K hg x hx he
  obtain ⟨hl,hr,_⟩:=colors P.sp
  have hu:=Guard.rim_closure hx
  have hv:Cut.cone P.sec x:=⟨hl.blocks P.sp (P.turns h ho hl) hg hu,hr.blocks P.sp (P.turns h ho hr) hg hu⟩
  exact (P.parts h _ hv he).resolve_left (fun e=>hg.outside (e ▸ hx.1))
theorem air (h:P.Aligned) (ho:P.Opened) (hb:P.B<P.h) (he:P.L<0):Hold.Jet.LocalAir P.sec:=by
  obtain ⟨hl,hr⟩:=P.poles h ho
  exact ⟨⟨P.sp,hl,hr⟩,P.merit h he,div_pos (mul_pos (mul_pos P.yp P.rpos) (sub_pos.mpr hb)) P.big,P.parts h⟩
end Chambers.Skies.Median.Jet.Table