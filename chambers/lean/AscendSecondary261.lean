import AscendLargerFlow261
import AscendSourceRatio261

/-! Switching the principal nest to the smaller saddle when
both residues are negative. This switch reverses displayed time. -/
open Set
noncomputable section
namespace Chambers.Ascend
open Chambers.Affine
open Bautin (Lane model)
open FourCycles
variable {p : Params} {m : Plane} {x : U}

theorem larger_switch (d : Definite.Direction p) (he : model p∈U) :
    JoinedIn U (model p) (rawOf d.v).make := by
  let b := Oblique.matrix p d.r
  let M : Matrix2 := ((b.a,b.c),(b.b,b.d))
  have hM : Affine.determinant M=b.det := by simp [M,Affine.determinant,Affine.wedge,Perko.Mat.det,mul_comm]
  have hd : 0<Affine.determinant M := by
    rw [hM,Oblique.matrix_det]
    exact abs_pos.mpr d.det.ne'
  have hp : Pushes M (Oblique.shift p d.r) (model p) (rawOf d.v).make := by
    apply Binest.push_vel hd.ne'
    intro z
    rw [←field_eval,←field_eval,spec_raw,model_field]
    change (Oblique.raw p d.r).field.eval ((Oblique.matrix p d.r).apply z+Oblique.shift p d.r)=
      (Oblique.matrix p d.r).apply (p.field.eval z)
    rw [Oblique.matrix_chart,Oblique.matrix_lin,Oblique.raw_velocity p d.r d.root d.det.ne']
  exact hp.joined hd he

theorem Stack.switching (t : Stack p m) (h : LargerSide p) (hb : p.β<0)
    (hj : JoinedIn U x.val (reflect (model p))) :
    ∃ (v : Params) (a : Plane), v.C<0 ∧ v.admissible ∧ 0<v.α ∧
      (1+v.A)*125*v.k*v.θ/32<v.β ∧ v.α<v.A*(v.β-v.θ) ∧
      v.field.trace a<0 ∧ Nonempty (Stack v a) ∧ JoinedIn U x.val (-(model v)) := by
  obtain ⟨G,P,r,hG,hm,hr,hn⟩ := t.up_cross
  obtain ⟨hs,ha⟩ := t.larger_source h
  obtain ⟨d,_,hB,hQ,hQ'⟩ := ChamberInputs.larger_direction h.pos h.left (sub_pos.mpr h.right)
    h.contrast h.theta
  obtain ⟨w,hw,hC,_,_,h₁,h₂⟩ := ChamberInputs.larger_source_ratios d hB hQ hQ' ha hb t.low.pos hs hm hr hn
  have hα := (ChamberInputs.negative_residues_small d hB hQ hQ' ha hb w).2.1
  let a := w.change.map (d.change.map m)
  have hy : 0<a.2 := by
    rw [show a.2=(d.change.map m).2/w.s from w.ordinate _]
    exact div_pos (d.upper t.good t.low.pos) w.hs
  have ht : w.params.field.trace a<0 := by
    unfold a
    rw [w.trace,d.trace]
    exact div_neg_of_pos_of_neg hs (mul_neg_of_neg_of_pos hB w.hs)
  have hm' := w.change.equilibrium (d.change.equilibrium t.low.zero)
  have hh := t.count
  rw [d.change.nest_count m,w.change.nest_count] at hh
  obtain ⟨s⟩ := stack hy hm' ht.ne hh
  have hneg : w.change.scale<0 := inv_neg''.mpr (mul_neg_of_neg_of_pos hB w.hs)
  have hpath := larger_switch d ((reflect_U _).mp hj.target_mem)
  have hrev := reversed_model (p:=rawOf d.v) w hneg hpath.target_mem
  exact ⟨_,a,hC,hw,hα,h₁,h₂,ht,⟨s⟩,(hj.trans (reflected_path _ hpath)).trans hrev⟩

end Chambers.Ascend
