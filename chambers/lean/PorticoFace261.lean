import PorticoRise261
import HingePierMeter261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
open Hinge.Pier (meter space speed frame undo)
variable {m:Plane} {M:Matrix2} {s:ℝ} {u:Data}
def normal (f:Coeff):Plane:=(f 4+2*f 11,-2*f 3-f 10)
lemma incidence (f:Coeff) (m p:Plane):tr f (p+m)=tr f m+wedge (normal f) p:=by simp [wedge,normal,tr];ring
def Frame (u:Data) (f:Coeff) (m:Plane):Prop:=∃(M:Matrix2) (s:ℝ),0<determinant M ∧ 0<s ∧ Pushes M m (s • Data.model u) f
lemma Frame.open' (h:Frame u f m) (hl:leadingTag f= -2):Data.Open u:=by
  obtain ⟨M,s,hM,hs,h⟩:=h
  have ha:=Hinge.Map.low ⟨_,_,h.inverse,det_inv_pos hM⟩ hl
  have hb:=Hinge.Pier.low_scale ha (inv_pos.mpr hs)
  rw [inv_smul_smul₀ hs.ne'] at hb;exact hb
lemma Frame.blank (h:Frame u f m) (hb:Blank f):Blank (Data.model u):=by
  obtain ⟨M,s,hM,hs,h⟩:=h
  refine ⟨?_,fun he=>hb.2 (h.orbital.carry_circuit (scale_circuit hs he))⟩
  rintro ⟨G,hG⟩;exact hb.1 ⟨_,h.conjugacy.periodic ((clockChange _ s hs.ne').periodic hG)⟩
lemma meter_scale (s:ℝ) (u:Data) (v:Plane):meter (s • Data.model u) 0 v=s^5*Affine.sq v*Data.score u:=by
  simp [meter,space,Data.model,hom,act,jac,tr,det,Affine.sq,Data.score];ring
lemma Frame.heat (h:Frame u f m) (hv:v≠0):∃r> (0:ℝ),meter f m v=r*Data.score u:=by
  obtain ⟨M,s,hd,hs,h⟩:=h
  have hw:=Hinge.Pier.meter_push h 0 (act (inv M) v)
  rw [act_zero,zero_add,act_inv _ _ hd.ne',meter_scale] at hw
  have hu:act (inv M) v≠0:=fun he=>hv (by rw [←act_inv M v hd.ne',he,act_zero])
  exact ⟨_,mul_pos (pow_pos hs _) (Affine.sq_pos hu),hw⟩
lemma frame_weak (h:Corners.Room f m) (ht:tr f m=0) (hd:Hinge.Direct f m) (hn:normal f≠0):
    ∃u,Frame u f m:=by
  let D:=Hinge.Pier.speed f m
  have hs:0<D:=Real.sqrt_pos.mpr h.det
  let K:=Hinge.spin f m (normal f)
  have hk:0<K:=hd _ hn
  let c:=D^2/K
  have hc:0<c:=by unfold c;positivity
  let z:=m-c • normal f
  let M:=frame f m z
  let g:=undo f m z
  have hz:m-z=c • normal f:=by unfold z;abel
  have hM:0<determinant M:=by
    have he:determinant M=D⁻¹*Hinge.spin f m (m-z):=by simp [M,D,determinant,frame,wedge,Hinge.spin];ring
    rw [he,hz];exact mul_pos (inv_pos.mpr hs) (hd _ (smul_ne_zero hc.ne' hn))
  have hw:Pushes M m (D • g) f:=by
    refine ⟨hM.ne',fun u=>?_⟩
    rw [show g=D⁻¹ • leftPair (rightPair f M m) (inv M) from rfl,smul_inv_smul₀ hs.ne',leftPair_spec,rightPair_spec,act_inv _ _ hM.ne']
  have h₀:vel g 0=0:=by
    have hh:=Hinge.zero_push hw.inverse h.zero
    rw [add_neg_cancel,vel,smul_hom,←vel,smul_eq_zero] at hh
    exact hh.resolve_left hs.ne'
  have h₁:det g 0=1:=by
    have hh:=(hw.eigenvalues 0).2
    rw [act_zero,zero_add,smul_det,show D^2=det f m from Real.sq_sqrt h.det.le] at hh
    exact mul_left_cancel₀ h.det.ne' (hh.symm.trans (mul_one _).symm)
  have h₂:act (jac g 0) (1,0)=(0,1):=by
    have he:=congrArg (fun N=>act N (1,0)) (hw.derivative 0)
    rw [act_zero,zero_add,act_comp,act_comp,Hinge.Pier.jac_smul,act_scale,Hinge.Pier.left M] at he
    have hh:act M (act (jac g 0) (1,0))=act M (0,1):=by
      rw [Hinge.Pier.right];change _=D⁻¹ • act (jac f m) M.1
      rw [he,inv_smul_smul₀ hs.ne']
    exact Function.LeftInverse.injective (g:=act (inv M)) (fun v=>inv_act _ _ hM.ne') hh
  have h₃ (p:Plane):tr g p=p.2:=by
    have he:=(hw.eigenvalues p).1
    rw [smul_tr,incidence,ht,zero_add] at he
    have hi:wedge (normal f) (act M p)=p.2*D⁻¹*c*K:=by
      unfold M frame K Hinge.spin;rw [hz,act_scale];simp [D,wedge,act];ring
    have hh:c*K=D^2:=div_mul_cancel₀ _ hk.ne'
    rw [hi,mul_assoc,hh] at he
    have hh:D⁻¹*D^2=D:=by field_simp
    rw [mul_assoc,hh,mul_comm] at he
    exact mul_left_cancel₀ hs.ne' he.symm
  let u:Data:=((g 3,g 4),(g 5,g 9))
  have he:g=Data.model u:=by
    have h₄:=h₃ (1,0)
    have h₅:=h₃ (0,1)
    have h₆:=h₃ 0
    simp [jac,act,Prod.ext_iff] at h₂
    simp [vel,hom,Prod.ext_iff] at h₀
    simp [det,tr,h₂.1,h₂.2] at h₁ h₄ h₅ h₆
    funext i;fin_cases i <;>simp [Data.model,u,Data.a,Data.b,Data.c,Data.d] <;>linarith
  exact ⟨u,M,D,hM,hs,he ▸ hw⟩
end Chambers.Portico
