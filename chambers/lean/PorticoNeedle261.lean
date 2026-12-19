import PorticoCompass261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Compass
variable {M N:Matrix2} {u:Offset.Raw} {m:Plane} {s:ℝ}
def normed (p:Plane):=‖p‖⁻¹ • p
def dial (M:Matrix2):Matrix2:=(normed M.1,normed M.2)
lemma unit (h:p≠0):‖normed p‖=1:=by rw [normed,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
lemma restore (h:p≠0):‖p‖ • normed p=p:=smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _
lemma first_axis:act M (1,0)=M.1:=by simp [act]
lemma last_axis:act M (0,1)=M.2:=by simp [act]
lemma true_frame (h:Pushes M m u.make f) (hd:0<determinant M) (ho:Hinge.Order u) (hp:0<u.C):
    Bearing f (dial M) ∧ basis f (dial M)=(M.1,normed M.2):=by
  have hl:0≤1+2*u.q:=by linarith only [ho.1]
  have hr:=ho.2.1
  have hn:M.1≠0:=by intro he;simp [determinant,wedge,he] at hd
  have hm:M.2≠0:=by intro he;simp [determinant,wedge,he] at hd
  let t:=‖M.1‖
  let s:=‖M.2‖
  have ht:0<t:=norm_pos_iff.mpr hn
  have hs:0<s:=norm_pos_iff.mpr hm
  let v:=normed M.1
  let w:=normed M.2
  have ha:hom f M.1 0=u.q • M.1:=by
    rw [←first_axis,h.boundary]
    rw [show hom u.make (1,0) 0=u.q • (1,0) by simp [hom,Offset.Raw.make],act_scale]
  have hb:hom f M.2 0=u.C • M.1:=by
    rw [←last_axis,h.boundary]
    rw [show hom u.make (0,1) 0=u.C • (1,0) by simp [hom,Offset.Raw.make],act_scale,first_axis]
  have hi:rate f M.1=1+2*u.q:=by rw [←first_axis,rate_push h];simp [rate,tr,Offset.Raw.make];ring
  have he:rate f v=t⁻¹*(1+2*u.q):=by rw [show v=t⁻¹ • M.1 from rfl,rate_scale,hi]
  have hq:hom f v 0=(t⁻¹*u.q) • v:=by
    rw [show v=t⁻¹ • M.1 from rfl,Axes.hom_scale,ha,smul_smul,smul_smul];congr 1;ring
  have hC:hom f w 0=(s⁻¹^2*u.C*t) • v:=by
    rw [show w=s⁻¹ • M.2 from rfl,Axes.hom_scale,hb,show M.1=t • v from (restore hn).symm,smul_smul,smul_smul]
  have hv:‖v‖=1:=unit hn
  have hq':‖hom f v 0‖= -(t⁻¹*u.q):=by
    rw [hq,norm_smul,Real.norm_eq_abs,abs_of_neg (mul_neg_of_pos_of_neg (inv_pos.mpr ht) hr),hv,mul_one]
  have hC':‖hom f w 0‖=s⁻¹^2*u.C*t:=by rw [hC,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),hv,mul_one]
  have hpos:0<wedge v w:=by
    unfold v w normed;rw [wedge_scale₁,wedge_scale₂]
    exact mul_pos (inv_pos.mpr ht) (mul_pos (inv_pos.mpr hs) hd)
  have hu:length f v=t⁻¹:=by rw [length,he,hq'];ring
  refine ⟨⟨hv,unit hm,hpos.le,he.symm ▸ mul_nonneg (inv_pos.mpr ht).le hl,?_,?_⟩,?_⟩
  · change hom f v 0= -‖hom f v 0‖ • v;rw [hq',neg_neg,hq]
  · change hom f w 0=‖hom f w 0‖ • v;rw [hC',hC]
  change ((length f v)⁻¹ • v,w)=(M.1,w)
  rw [hu,inv_inv,show t • v=M.1 from restore hn]
end Compass
end Chambers.Portico
