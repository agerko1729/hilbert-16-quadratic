import HingePier261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Affine
open Ore.Gust (Vec raw power)
namespace Pier
variable {f g:Coeff} {m z w u v:Plane} {M N:Matrix2} {p q:Vec} {s t:ℝ}

def speed (f:Coeff) (m:Plane):=Real.sqrt (det f m)
def frame (f:Coeff) (m z:Plane):Matrix2:=(m-z,(speed f m)⁻¹ • act (jac f m) (m-z))
def undo (f:Coeff) (m z:Plane):Coeff:=(speed f m)⁻¹ • leftPair (rightPair f (frame f m z) m) (inv (frame f m z))
def code (f:Coeff):Vec:=(f 4,-f 5,-f 10,f 11+1)
def read (f:Coeff) (m z:Plane):Vec:=code (undo f m z)
theorem pole_eq (f:Coeff) (m z:Plane):act (frame f m z) pole+m=z:=by ext <;>simp [pole,act,frame]
theorem left (M:Matrix2):act M (1,0)=M.1:=by simp [act]
theorem right (M:Matrix2):act M (0,1)=M.2:=by simp [act]
theorem initial (p:Vec):act (jac (raw p) 0) (1,0)=(0,1):=by simp [act,raw,Ore.F,jac]
theorem base (p:Vec):code (raw p)=p:=by simp [code,raw,Ore.F,Ore.Gust.d]
namespace Post
variable (h:Post f m z)
include h
theorem pos:0<speed f m:=Real.sqrt_pos.mpr h.room.det
theorem vol:0<determinant (frame f m z):=by
  have he:determinant (frame f m z)=(speed f m)⁻¹*spin f m (m-z):=by
    simp [determinant,frame,wedge,spin];ring
  rw [he];exact mul_pos (inv_pos.mpr h.pos) (h.ccw _ (sub_ne_zero.mpr h.off))
theorem pushes:Pushes (frame f m z) m (speed f m • undo f m z) f:=by
  refine ⟨h.vol.ne',fun u=>?_⟩
  rw [undo,smul_inv_smul₀ h.pos.ne',leftPair_spec,rightPair_spec,act_inv _ _ h.vol.ne']
theorem post:Post (undo f m z) 0 pole:=by
  have hp:act (inv (frame f m z)) z + -act (inv (frame f m z)) m=pole:=by
    rw [←sub_eq_add_neg,←act_sub,show z-m=act (frame f m z) pole from (eq_sub_of_add_eq (pole_eq f m z)).symm,inv_act _ _ h.vol.ne']
  have ha:=h.push h.pushes.inverse (det_inv_pos h.vol)
  rw [add_neg_cancel,hp] at ha
  simpa only [inv_smul_smul₀ h.pos.ne'] using ha.scale (inv_pos.mpr h.pos)
theorem one:det (undo f m z) 0=1:=by
  have hh:=(h.pushes.eigenvalues 0).2
  rw [act_zero,zero_add,smul_det,speed,Real.sq_sqrt h.room.det.le] at hh
  exact mul_left_cancel₀ h.room.det.ne' (hh.symm.trans (mul_one _).symm)
theorem column:act (jac (undo f m z) 0) (1,0)=(0,1):=by
  have he:=congrArg (fun N=>act N (1,0)) (h.pushes.derivative 0)
  rw [act_zero,zero_add,act_comp,act_comp,jac_smul,act_scale,left (frame f m z)] at he
  have hh:act (frame f m z) (act (jac (undo f m z) 0) (1,0))=act (frame f m z) (0,1):=by
    rw [right];change _=(speed f m)⁻¹ • act (jac f m) (frame f m z).1
    rw [he,inv_smul_smul₀ h.pos.ne']
  exact Function.LeftInverse.injective (g:=act (inv (frame f m z))) (fun v=>inv_act _ _ h.vol.ne') hh
theorem shape:undo f m z=raw (read f m z):=by
  let g:=undo f m z
  have he:tr g 0=0:=h.post.flat
  have ha:vel g pole=0:=h.post.hot.1
  have hb:vel g 0=0:=h.post.room.zero
  have hd:det g 0=1:=h.one
  have ht:act (jac g 0) (1,0)=(0,1):=h.column
  simp [jac,act,Prod.ext_iff] at ht
  simp [vel,hom,pole,Prod.ext_iff,ht.1,ht.2] at ha hb
  simp [tr,det,ht.1,ht.2] at he hd
  change g=Ore.standard g
  ext i;fin_cases i <;>simp [Ore.F,Ore.standard] <;>linarith
theorem city:read f m z∈Ore.City:=by
  have ha:=h.post
  rw [h.shape] at ha
  exact ⟨ha.room.low,Ore.axis ..,ha.hot⟩
theorem view:View (read f m z) f m z:=
  ⟨frame f m z,speed f m,h.vol,h.pos,by rw [←h.shape];exact h.pushes,pole_eq ..⟩
end Post

end Pier

end Chambers.Hinge
