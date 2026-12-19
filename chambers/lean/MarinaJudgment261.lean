import MarinaForms261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Marina
open Chambers.Affine
variable {f g:Coeff} {m:Plane} {q B C s t x:ℝ} {L:Matrix2}
open FourCycles Ascend Confinement
open Ascend.Basin.Shove (coeff tilted tippedGap)
variable {y k l r u:ℝ}
open Offset (Raw)
variable {p:Raw}
theorem Claim.fail (h:Claim f m) (k:Corners.Room f m) (w:Tests.Clean (field f) m):False:=
  w.no_neutral (fun _ x=>k.surround x) h.2.2.1
theorem Claim.station (h:Claim p.make m) (he:Sharp p.q p.B p.C):Corners.Room p.make m:=
  ⟨Corners.ChamberTag he.2.1 he.pos rfl rfl rfl,(field_eval ..).symm.trans h.1.1,(good_det h.1).trans_eq (field_det ..)⟩
theorem Claim.marked (h:Claim p.make m) (he:Sharp p.q p.B p.C):m∈(Tests.chart p).field.marks:=by
  obtain ⟨G,P,r,hr,hd⟩:=(Return.neutral_iff_return _).mp h.2.2.1
  rw [←Tests.spec]
  exact ⟨_,strong_orbit hr.1 h.1.1 (horizontal p) ((field_trace ..).trans_ne h.2.1)
    ((h.station he).surround hr.1)⟩
theorem Claim.judge (h:Claim p.make m) (hy:0<m.2) (ht:0<tr p.make m) (he:Sharp p.q p.B p.C):
    ∃ w:(Tests.chart p).Roots, w.change.scale<0 ∧ LeastSide w.params ∧
      Claim (Bautin.model w.params) (act (Ascend.matrix w) m+0):=by
  by_cases hg:p.g=0
  · exact (h.fail (h.station he) (Tests.line_clean hg he.2.1.ne (by linarith [he.2.1]) he.2.2.2 he.pos.ne'
      (h.station he).zero ht.ne')).elim
  have hh:p.N≠0:=mul_ne_zero (mul_ne_zero he.2.2.2 (by linarith [he.1])) hg
  rcases ChamberCorners.all_roots (h.marked he) hy hh with ⟨⟨w⟩⟩|⟨⟨w⟩⟩
  · have ha:0<(act (Ascend.matrix w) m+0).2:=by rw [Ascend.mat];exact Tests.Roots.mot w hy
    have hp:LeastSide w.params:=⟨div_pos w.hr w.hs,he.1,he.2.1,Ascend.least_strict w he.1 he.2.1 he.2.2.1⟩
    have k:=h.move w.change.nz (push_model w)
    rcases lt_or_gt_of_ne w.change.nz with hn|hn
    · exact ⟨w,hn,hp,k⟩
    have hs:0<tr (neg w.params).make (act (Ascend.matrix w) m+0):=by
      rw [mn,((push_model w).eigenvalues m).1,smul_tr]
      exact mul_pos hn ht
    apply False.elim
    apply h.fail (h.station he)
    exact Tests.Clean.unscale w.change.nz (Tests.Clean.unpush (push_model w) (cautionn hp ha hs k.1 k.2.2.2))
  have ha:0<(act (Tests.Both.matrix w) m+0).2:=by rw [Tests.Both.mat,w.ordinate];exact div_pos hy w.hr
  have hp:w.params.SmallRegion:=⟨Tests.Both.regular w (.inl he.2.1) (by linarith [he.1]),he.1,he.2.1,
    pos_of_mul_pos_left (he.2.2.1.trans_eq w.L_score.symm) (by positivity)⟩
  have k:=h.move w.change.nz (Tests.Both.push w)
  apply False.elim
  apply h.fail (h.station he)
  exact Tests.Clean.unscale w.change.nz (Tests.Clean.unpush (Tests.Both.push w) (cautionp hp ha k.2.1 k.1 k.2.2.2))

end Chambers.Rock.Marina
