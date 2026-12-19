import RockGuard261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Rock
open FourCycles Confinement One.Stable Ascend
open Perturb (coefficients)
open Offset (Raw)
open Tests (Ceiling chart spec)
variable {p:Raw} {F:FourCycles.Field} {m:Plane} {x y:ℝ}
structure Canopy (p:Raw) (m:Plane):Prop where
  left: -(1/2)<p.q
  right:p.q<0
  strict:0<(chart p).score
  green:0<p.g
  mixed:p.B≠0
  high:0<m.2
  side:0<p.B → 0<tr p.make m
theorem Canopy.ceiling (z:Canopy p m):Ceiling (field p.make) m:=by
  by_cases hm:m∈(chart p).field.marks
  swap
  · rw [Ceiling,spec,not_nonempty_iff_eq_empty.mp hm,encard_empty]
    exact bot_le
  have hb:0<1+2*p.q:=by linarith only [z.left]
  have hn:(chart p).B*(1+2*(chart p).q)*(chart p).g≠0:=mul_ne_zero (mul_ne_zero z.mixed hb.ne') z.green.ne'
  rw [spec]
  rcases ChamberCorners.all_roots hm z.high hn with ⟨⟨w⟩⟩|⟨⟨w⟩⟩
  · have hs:0<p.B:=by
      have hh:0<(1+2*(chart p).q)*(chart p).g:=mul_pos hb z.green
      rw [w.prod] at hh
      exact pos_of_mul_pos_left (pos_of_mul_pos_left hh w.hr.le) w.hs.le
    have h:LeastSide w.params:=⟨div_pos w.hr w.hs,z.left,z.right,least_strict w z.left z.right z.strict⟩
    have hu:=Tests.Roots.mot w z.high
    have he: w.params.field.eval (w.change.map m)=0:=by
      have he:=((disk_marks _).subset_good hm).1
      rw [w.change.velocity,he,map_zero,smul_zero]
    have ht:0<w.params.field.trace (w.change.map m):=by
      rw [Tests.Roots.scalar]
      change 0<(p.B*w.s)⁻¹*(chart p).field.trace m
      rw [←spec,field_trace]
      exact mul_pos (inv_pos.mpr (mul_pos hs w.hs)) (z.side hs)
    rw [Params.mark_trace h.hp hu he,Params.h,div_pos_iff_of_pos_right hu] at ht
    have hv:=sub_pos.mp (pos_of_mul_pos_left ht (by linarith only [hu]))
    exact Ceiling.pull w.change (ChamberNegative.source_two h.pos h.left h.right h.theta he hv)
  have hy:0<(w.change.map m).2:=by rw [w.ordinate];exact div_pos z.high w.hr
  have hp:=Tests.Both.regular w (.inl z.right) (by linarith only [z.left])
  have hl:0<w.params.L:=pos_of_mul_pos_left (z.strict.trans_eq w.L_score.symm) (by positivity)
  exact Ceiling.pull w.change (DoubleParams.small_positive_count _ hp z.left z.right hl hy)
end Chambers.Rock