import PorticoTiePort261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
open Rock.Marina (Beach Sharp poly)
variable {L:Matrix2} {q B C:ℝ}
lemma turn_low (hf:leadingTag f= -2):leadingTag (-reflect f)= -2:=by
  apply Binary.negdef_iff.mpr
  intro x y h
  have he:=Binary.negdef_iff.mp hf x (-y) (by simpa using h)
  simp [Binary.halfJac,reflect] at he ⊢;linarith only [he]
lemma turn_free (hf:¬circuit f):¬circuit (-reflect f):=by
  intro he
  have hi:=reverse_circuit he
  rw [neg_one_smul,neg_neg] at hi
  exact hf (reflect_twice f ▸ (reflect_frame (reflect f)).carry_circuit hi)
lemma turn_zero (h:vel f 0=0):vel (-reflect f) 0=0:=by
  simp [vel,hom,reflect,Prod.ext_iff] at h ⊢;exact h
lemma turn_tr:tr (-reflect f) 0= -tr f 0:=by simp [tr,reflect,add_comm]
lemma turn_det:det (-reflect f) 0=det f 0:=by simp [det,reflect]
lemma turn_jac:(jac (-reflect f) 0).1.2=(jac f 0).1.2:=by simp [jac,reflect]
lemma turn_normal:(normal (-reflect f)).2= -(normal f).2:=by simp [normal,reflect];ring
lemma aboard (h:Beach (reflect f) q B C L):Border f (-reflect (poly q B C L)):=by
  have hg:Continuous (fun A:Matrix2=> -reflect (poly q B C A)):=(reflect_cont.comp Rock.Marina.cont_poly).neg
  apply (hg.tendsto L).frequently
  refine (mem_closure_iff_frequently.mp h.close).mono ?_
  rintro K ⟨hk,hj⟩
  have ht:=Ascend.Basin.flipped_path _ (Ascend.reflected_path _ hj)
  rw [reflect_twice] at ht
  exact ⟨turn_zero Rock.Marina.zero,turn_tr.trans_lt (neg_neg_of_pos hk.trace),ht⟩
lemma dock (h:Beach (reflect f) q B C L) (hs:Sharp q B C) (hz:trace L=0):
    ∃u:Data,Data.Open u ∧ Border f (Data.model u) ∧ ¬circuit (Data.model u):=by
  let g:= -reflect (poly q B C L)
  have hr:Corners.Room g 0:=⟨turn_low h.room.low,turn_zero h.room.zero,h.room.det.trans_eq turn_det.symm⟩
  have ht:tr g 0=0:=by rw [show g= -reflect _ from rfl,turn_tr,Rock.Marina.trace_zero,hz,neg_zero]
  have hd:Hinge.Direct g 0:=mark_positive ht hr.det (by rw [show g= -reflect _ from rfl,turn_jac,Rock.Marina.jac_zero];exact h.up)
  have hn:normal g≠0:=by
    intro he;have hi:=congrArg Prod.snd he
    rw [show g= -reflect _ from rfl,turn_normal] at hi
    simp [normal,poly] at hi;linarith only [hi,hs.1]
  obtain ⟨u,hk⟩:=frame_weak hr ht hd hn
  refine ⟨u,hk.open' hr.low,hk.border (aboard h).near,?_⟩
  obtain ⟨M,s,_,hu,he⟩:=hk
  exact fun hc=>turn_free h.noloop (he.orbital.carry_circuit (scale_circuit hu hc))
theorem landing {a:Last.Row} (ha:a∈Last.sector 1 1 3):Known a.val ∨ Tie a.val ∨
    ∃u:Data,Data.Open u ∧ Border a.val (Data.model u) ∧ ¬circuit (Data.model u):=by
  obtain ⟨q,B,C,L,hs,h⟩:=Rock.Marina.enter ha
  rcases h.event with hz|⟨ht,_⟩
  · exact .inr (.inr (dock h hs hz))
  have he:Quay.trans (reflect a.val)= -a.val:=by rw [Quay.trans,reflect_twice]
  have ho:(field (-a.val)).cycles.encard=1:=congrArg Prod.fst ((sizes_neg a.val 0).symm.trans ha.2.2)
  obtain ⟨v,hv⟩:=Quay.from_beach h hs ht (he.symm ▸ ho)
  rw [he] at hv
  exact (harbor hv).imp_right Or.inl
end Chambers.Portico
