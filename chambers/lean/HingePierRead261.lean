import HingePierFrame261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Affine
open Ore.Gust (Vec raw power)
namespace Pier
variable {f g:Coeff} {m z w u v:Plane} {M N:Matrix2} {p q:Vec} {s t:ℝ}

theorem agrees (h:Post f m z) (hv:View p f m z):read f m z=p:=by
  obtain ⟨M,s,hd,hs,hh,hz⟩:=hv
  have he:det f m=s^2:=by
    have he:=(hh.eigenvalues 0).2
    rw [act_zero,zero_add,smul_det,raw,Ore.positive,mul_one] at he
    exact he
  have hk:speed f m=s:=by rw [speed,he,Real.sqrt_sq hs.le]
  have hm:M.1=m-z:=by
    have ha:act M pole= -M.1:=by ext <;>simp [act,pole]
    rw [ha] at hz;rw [←hz];abel
  have hr:=congrArg (fun N=>act N (1,0)) (hh.derivative 0)
  rw [act_zero,zero_add,act_comp,act_comp,jac_smul,initial,act_scale,left,right,hm] at hr
  have hM:M=frame f m z:=Prod.ext hm (by simp only [frame,hk,hr,inv_smul_smul₀ hs.ne'])
  rw [hM,←hk] at hh
  have ha:=h.pushes.inverse.unique hh.inverse
  have hq:undo f m z=raw p:=by simpa only [inv_smul_smul₀ h.pos.ne'] using congrArg ((speed f m)⁻¹ • ·) ha
  rw [read,hq,base]
abbrev Input:=Coeff×Plane×Plane
def atP (x:Input):=read x.1 x.2.1 x.2.2
set_option maxHeartbeats 1250000 in
theorem Post.cont (h:Post f m z):ContinuousAt atP (f,m,z):=by
  let R:=fun x:Input=>speed x.1 x.2.1
  let M:=fun x:Input=>frame x.1 x.2.1 x.2.2
  have hR:Continuous R:=by unfold R speed det;fun_prop
  have h₀:R (f,m,z)≠0:=h.pos.ne'
  have hM:ContinuousAt M (f,m,z):=by
    unfold M frame
    apply ContinuousAt.prodMk (by fun_prop)
    apply (hR.continuousAt.inv₀ h₀).smul
    unfold act jac;fun_prop
  have h₁:determinant (M (f,m,z))≠0:=h.vol.ne'
  have hj:ContinuousAt inv (M (f,m,z)):=by unfold inv adj determinant wedge at *;fun_prop (disch:=assumption)
  have hl:Continuous (fun x:Coeff×Matrix2=>leftPair x.1 x.2):=SaddleForm.left_cont continuous_fst continuous_snd
  have hr:Continuous (fun x:Coeff×Matrix2×Plane=>rightPair x.1 x.2.1 x.2.2):=
    SaddleForm.right_cont continuous_fst continuous_snd.fst continuous_snd.snd
  have ht:Continuous code:=by unfold code;fun_prop
  exact ht.continuousAt.comp ((hR.continuousAt.inv₀ h₀).smul (hl.continuousAt.comp
    ((hr.continuousAt.comp (continuousAt_fst.prodMk (hM.prodMk continuousAt_snd.fst))).prodMk (hj.comp hM))))
theorem View.eq (h:View p f m z) (hp:p∈Ore.City):read f m z=p:=agrees (h.post hp) h
theorem sober (p:Vec):View p (raw p) 0 pole:=by
  have hv:0<determinant Id2:=by norm_num [determinant,Id2,wedge]
  exact ⟨Id2,1,hv,zero_lt_one,by rw [one_smul];simpa only [change_id] using change_spec Id2 0 (raw p) hv.ne',by simp [act_id]⟩

end Pier

end Chambers.Hinge
