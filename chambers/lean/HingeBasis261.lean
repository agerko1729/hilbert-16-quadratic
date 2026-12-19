import HingeCover261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
def spin (f:Coeff) (z v:Plane):=wedge v (act (jac f z) v)
def atEdge (f:Coeff) (z w:Plane):=spin f z (w-z)
def All (f:Coeff) (z:Plane):=∀v,ang f v=0→0≤spin f z v
def Fair (f:Coeff) (m z:Plane):=∀w,vel f w=0→w≠z→w≠m→0<atEdge f z w
def eligible (f:Coeff) (m z:Plane):=vel f z=0 ∧ det f z<0 ∧ 0<tr f z ∧ Fair f m z
def Direct (f:Coeff) (m:Plane):=∀v,v≠0→0<spin f m v
theorem flip (hz:vel f z=0) (hw:vel f w=0):atEdge f z w= -atEdge f w z:=by
  unfold atEdge spin
  rw [Sector.secant hz hw,Sector.secant hw hz]
  simp [wedge,hom];ring
theorem spin_push (h:Pushes M u f g) (z v:Plane):
    spin g (act M z+u) (act M v)=determinant M*spin f z v:=by
  rw [spin,←act_comp,h.derivative,act_comp,act_wedge];rfl
theorem edge_push (h:Pushes M u f g) (z v:Plane):
    atEdge g (act M z+u) (act M v+u)=determinant M*atEdge f z v:=by
  rw [atEdge,add_sub_add_right_eq_sub,←act_sub,spin_push h];rfl
theorem All.push (ha:All f z) (h:Pushes M u f g) (hd:0<determinant M):All g (act M z+u):=by
  intro v hv
  rw [←act_inv M v hd.ne'] at hv ⊢
  rw [spin_push h];rw [h.angular] at hv
  exact mul_nonneg hd.le (ha _ ((mul_eq_zero.mp hv).resolve_left hd.ne'))
theorem inj (h:Pushes M u f g):Injective (fun v=>act M v+u):=by
  intro a b he
  exact (inv_act M a h.nonsingular).symm.trans
    ((congrArg _ (add_right_cancel he)).trans (inv_act M b h.nonsingular))
theorem zero_push (h:Pushes M u f g) (hz:vel f z=0):vel g (act M z+u)=0:=by rw [h.forward,hz,act_zero]
theorem direct_of {p:Raw} (hd:Rock.Spring.Double p m):Direct p.make m:=by
  intro v hv
  have hk:0<(jac p.make m).1.2:=by simpa [jac,Raw.make] using hd.1.pos
  exact pos_of_mul_pos_right ((Wheel.Wash.focus hd.view.2.2).sign hv) hk.le
theorem enter {A B:ℝ} (hf:Rock.Spring.Family p A B) (hd:Rock.Spring.Double p m)
    (hr:Rock.Spring.Slope.Ray p r) (hz:Rock.Spring.Slope.Strict p r):
    ∃z,eligible p.make m z:=by
  obtain ⟨z,hz,ha⟩:=hz
  exact ⟨z,hz.zero,hz.det,hz.heat,fun _=>Rock.Spring.Slope.South.edge hf hd hr hz ha⟩

end Chambers.Hinge
