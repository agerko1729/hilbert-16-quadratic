import MarinaJudgment261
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
theorem center_match (h:vel p.make m=0):
    Pushes Id2 m (poly p.q p.B p.C (jac p.make m)) p.make:=by
  apply Binest.push_vel id_pos.ne'
  intro z
  rw [act_id,act_id,show vel (poly _ _ _ _) z=lead p.q p.B p.C z+act (jac p.make m) z by rw [vel,full,one_smul]]
  have he:=congrArg Prod.fst h
  have hf:=congrArg Prod.snd h
  simp [vel,hom,Raw.make] at he hf
  ext <;> simp [vel,hom,Raw.make,lead,jac,act]
  · linear_combination he
  linear_combination hf
theorem section_entry (h:Corners.Strict 1 p m):
    Sharp p.q p.B p.C ∧ jac p.make m∈mates p.make p.q p.B p.C:=by
  have hk:=center_match h.zero
  have hv:=hk.sizes_eq 0
  have ht:tr p.make m=tr (poly p.q p.B p.C (jac p.make m)) 0:=by
    simpa only [act_zero,zero_add] using (hk.eigenvalues 0).1
  rw [act_zero,zero_add,h.count] at hv
  have hi:(sizes (poly p.q p.B p.C (jac p.make m)) 0).2=1:=congrArg Prod.snd hv
  have ha:=occupied_focus (occupied_iff.mpr (hi.trans_ne one_ne_zero))
  have hh:Node.Focus (jac p.make m):=by
    rw [Node.Focus,←trace_zero (q:=p.q) (B:=p.B) (C:=p.C),←det_zero (q:=p.q) (B:=p.B) (C:=p.C)]
    exact ha.2
  have hy:0<(jac p.make m).1.2:=by simpa [jac,Raw.make] using h.upper
  have hr:Wheel.Rotor (poly p.q p.B p.C (jac p.make m)):=⟨zero,fun z hn=>by
    rw [Wheel.initial,jac_zero];exact pos_of_mul_pos_right (hh.sign hn) hy.le⟩
  have hu:=hk.regular.mp h.reg
  refine ⟨⟨h.left,h.right,h.sharp,?_⟩,⟨hu,ht ▸ h.source,hr,hi⟩,(hk.joined id_pos hu).symm⟩
  exact left_ne_zero_of_mul (left_ne_zero_of_mul h.mixed)
theorem enter {a:Last.Row} (h:a∈Last.sector 1 1 3):
    ∃q B C L,Sharp q B C ∧ Beach (reflect a.val) q B C L:=by
  obtain ⟨ha,hb⟩:=Corners.typed h
  obtain ⟨p,m,h,hj⟩:=Corners.extract ha hb (by decide)
  obtain ⟨p,m,h,hk⟩:=h.strict
  obtain ⟨hs,h₁,h₂⟩:=section_entry h
  obtain ⟨t,ht⟩:=start h₁
  have hm:=Ascend.reflected_path _ hj
  rw [reflect_twice] at hm
  exact ⟨_,_,_,_,hs,ht.stop hs.2.1 hs.pos ((hm.trans hk).trans h₂)⟩
abbrev raw (q B C:ℝ) (L:Matrix2):=loose (poly q B C L)
def place (L:Matrix2):Plane:=(L.2.2,L.1.2)
theorem slide (q B C:ℝ) (L:Matrix2):
    Pushes Id2 (place L) (poly q B C L) (raw q B C L).make:=Rock.extract (f:=poly q B C L) ⟨rfl,rfl,rfl⟩
theorem Beach.up (h:Beach f q B C L):0<(place L).2:=by
  simpa [Wheel.initial,act,Affine.wedge,place] using h.spin.rot (1,0) (by simp)
theorem Beach.danger (h:Beach f q B C L) (ht:0<trace L):Claim (poly q B C L) 0:=by
  have hn:neutral (poly q B C L):=(h.event.resolve_left ht.ne').2
  obtain ⟨G,P,r,hr,hd⟩:=(Return.neutral_iff_return _).mp hn
  have hu:=h.room.surround hr.1
  obtain ⟨z,hz,hz',⟨T,hT,ht'⟩,rfl⟩:=hr.1
  exact ⟨enclosed_good (L:=⟨z,hz,hz',T,hT,ht'⟩) hu ((field_eval ..).trans zero),
    trace_zero.trans_ne ht.ne',hn,h.robust ht⟩
theorem Beach.strong (h:Beach f q B C L) (hs:Sharp q B C) (ht:0<trace L):
    ∃w:(Tests.chart (raw q B C L)).Roots,w.change.scale<0 ∧ LeastSide w.params ∧
      Claim (Bautin.model w.params) (act (Ascend.matrix w) (place L)+0):=by
  have hh:Pushes Id2 (place L) ((1:ℝ) • poly q B C L) (raw q B C L).make:=by rw [one_smul];exact slide q B C L
  have hc:Claim (raw q B C L).make (place L):=by
    simpa only [act_zero,zero_add] using (h.danger ht).move one_ne_zero hh
  have hk:=((slide q B C L).eigenvalues 0).1
  rw [act_zero,zero_add,trace_zero] at hk
  exact hc.judge h.up (hk.symm ▸ ht) hs

end Chambers.Rock.Marina
