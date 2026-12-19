import HingeChoice261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
open Rock.Spring.Slope.South
theorem leading (hq:p.q<0) (hr:Rock.Spring.Slope.Ray p r) (he:E p x):
    x=r ∨ x=other p r:=by
  have h:(x-r)*((1-p.q)*(x+r)-p.B)=0:=by
    unfold E at he
    linear_combination he-hr.2.1
  rcases mul_eq_zero.mp h with h|h
  · exact .inl (sub_eq_zero.mp h)
  right;unfold other
  rw [eq_sub_iff_add_eq,eq_div_iff (by linarith:1-p.q≠0)]
  linarith only [h]
theorem aligned (hq:p.q<0) (hr:Rock.Spring.Slope.Ray p r) (hz:0<z.2)
    (ha:0<Rock.Spring.Slope.side p r z) (hb:0<Rock.Spring.Slope.side p (other p r) z):Aligned p.make z:=by
  intro v hv hh
  rcases eq_or_ne v.2 0 with hk|hk
  · have hj:v.1≠0:=fun h=>hv (Prod.ext h hk)
    have h:spin p.make z v=v.1^2*z.2:=by simp [spin,wedge,act,jac,Raw.make,hk];ring
    rw [h];exact mul_pos (sq_pos_of_ne_zero hj) hz
  let x:=v.1/v.2
  have h:v=v.2 • (x,1):=by ext <;>simp [x,hk] <;>field_simp
  rw [h,Sector.scale_a] at hh
  have hc:ang p.make (x,1)=0:=(mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hk)
  have he:E p x:=by
    simp [ang,hom,Raw.make] at hc
    unfold E
    linarith only [hc]
  rw [h,scale,spin,jac_eq he]
  apply mul_pos (sq_pos_of_ne_zero hk)
  rcases leading hq hr he with hl|hl
  · rwa [hl]
  rwa [hl]
theorem beginHot {A B:ℝ} (hf:Rock.Spring.Family p A B) (hd:Rock.Spring.Double p m)
    (hr:Rock.Spring.Slope.Ray p r) (hz:Rock.Spring.Slope.Strict p r):∃z,Hot p.make z:=by
  obtain ⟨z,hz,ha⟩:=hz
  exact ⟨z,hz.zero,hz.det,hz.heat,aligned hf.leading.1 hr hz.y ha (signs hf hd hr hz ha)⟩
theorem aligned_of (h:Direct f m):Aligned f m:=fun _ hn _=>h _ hn
theorem Hot.eligible (h:Hot f z) (hr:Corners.Room f m) (hd:Direct f m):eligible f m z:=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.fair hr hd h.1 (by rintro rfl;exact h.2.1.not_ge hr.det.le)⟩

end Chambers.Hinge
