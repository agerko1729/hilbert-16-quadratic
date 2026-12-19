import HingeFrame261
import HingeCone261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
open Rock.Spring.Slope.South
theorem distinct (hz:vel p.make z=0) (hw:vel p.make w=0) (hh:atEdge p.make z w<0):w.2≠z.2:=by
  intro he
  unfold atEdge spin at hh
  rw [chord hz hw,he,sub_self,neg_zero,zero_mul] at hh
  exact lt_irrefl _ hh
theorem exact_sec (hz:vel p.make z=0) (hw:vel p.make w=0) (hh:atEdge p.make z w<0):
    wing p z (sec z w)<0 ∧ wing p z (sec z w)= -(w.2-z.2)*cut p (sec z w) 1:=by
  have hy:=distinct hz hw hh
  unfold atEdge spin at hh;rw [flap hy] at hh
  refine ⟨neg_of_mul_neg_left hh (sq_nonneg _),?_⟩
  have h:=chord hz hw;rw [flap hy] at h
  have hc:cut p (w.1-z.1) (w.2-z.2)=cut p (sec z w) 1*(w.2-z.2)^2:=by
    unfold cut sec;field_simp
  rw [hc,←mul_assoc] at h
  exact mul_right_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr hy)) h

theorem unique_sec (hz:vel p.make z=0) (hw:vel p.make w=0) (hv:vel p.make v=0)
    (hs:atEdge p.make z w<0) (ht:atEdge p.make z v<0)
    (ha:All p.make z) (hq:p.q<0) (hc:0<p.C):w=v:=by
  obtain ⟨r,hr⟩:=Rock.Spring.Slope.ray hq hc
  have hh (t:ℝ) (he:E p t):0≤wing p z t:=by
    apply ha
    simp [ang,hom,Raw.make]
    unfold E at he
    linear_combination he
  have hy:0≤z.2:=by
    simpa [spin,wedge,act,jac,Raw.make] using ha (1,0) (by simp [ang,hom,Raw.make])
  obtain ⟨h₁,hw'⟩:=exact_sec hz hw hs
  obtain ⟨h₂,hv'⟩:=exact_sec hz hv ht
  have hk:=single hq hc hr hy (hh r hr.2.1) (hh _ (other_eq hq hr))
    (root hz hw (distinct hz hw hs)) (root hz hv (distinct hz hv ht)) h₁ h₂
  rw [hk] at hw'
  have he:w.2=v.2:=by
    have hn:=right_ne_zero_of_mul (hv'.symm.trans_ne h₂.ne)
    have hl:=mul_right_cancel₀ hn (hw'.symm.trans hv')
    linarith only [hl]
  unfold sec at hk;rw [he] at hk
  have hm:=congrArg (fun t=>t*(v.2-z.2)) hk
  simp only [div_mul_cancel₀ _ (sub_ne_zero.mpr (distinct hz hv ht))] at hm
  exact Prod.ext (by linarith only [hm]) he

theorem unique_edge (hl:leadingTag f= -2)
    (hz:vel f z=0) (hw:vel f w=0) (hv:vel f v=0)
    (hs:atEdge f z w<0) (ht:atEdge f z v<0) (ha:All f z):w=v:=by
  obtain ⟨p,hp,hq⟩:=least hl
  have hc:=positive (hp.low hl)
  obtain ⟨M,u,h,hd⟩:=hp
  apply inj h
  exact unique_sec (zero_push h hz) (zero_push h hw) (zero_push h hv)
    ((edge_push h z w).trans_lt (mul_neg_of_pos_of_neg hd hs))
    ((edge_push h z v).trans_lt (mul_neg_of_pos_of_neg hd ht)) (ha.push h hd) hq.2.1 hc
theorem excludes (hr:Corners.Room f m) (hd:Direct f m) (hz:eligible f m z)
    (hw:vel f w=0) (hm:w≠m) (ha:All f w):w=z:=by
  by_contra hn
  have h:=unique_edge hr.low hw hr.zero hz.1
    ((flip hw hr.zero).trans_lt (neg_neg_of_pos (hd _ (sub_ne_zero.mpr hm))))
    ((flip hw hz.1).trans_lt (neg_neg_of_pos (hz.2.2.2 w hw hn hm))) ha
  rw [←h] at hz
  exact hz.2.1.not_ge hr.det.le

end Chambers.Hinge
