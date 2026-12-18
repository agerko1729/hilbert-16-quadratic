import CrowdGround261

open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Offset (Raw)
variable {p : Raw} {x u y : ℝ} {m : Plane}
namespace Ground
variable (h : Ground p x u y)
include h
theorem saddle : det p.make (x,0)<0 := by
  simp [det,Raw.make,h.d_eq]
  linarith only [mul_neg_of_pos_of_neg (mul_pos h.lo h.positive) (sub_neg.mpr h.big)]
theorem source_node : 0<det p.make (u,0) ∧ 0<tr p.make (u,0) := by
  simp [det,tr,Raw.make,h.d_eq]
  have hd := mul_pos h.lo (sub_pos.mpr h.big)
  constructor <;> linarith only [hd,h.other,mul_pos h.other hd]
theorem source_high : 0<det p.make (0,y) ∧ 0<tr p.make (0,y) := by
  simp [det,tr,Raw.make,h.sum]
  have hd := mul_neg_of_neg_of_pos h.toModel.cp (sub_pos.mpr (h.low.trans h.high))
  constructor <;> linarith only [h.heat,mul_neg_of_neg_of_pos hd h.high]
theorem sink : 0<det p.make (0,oppositeY p y) ∧ tr p.make (0,oppositeY p y)<0 := by
  simp [det,tr,Raw.make,h.sum]
  have hd := mul_neg_of_neg_of_pos h.toModel.cp (sub_pos.mpr (h.low.trans h.high))
  constructor <;> linarith only [h.falls,mul_neg_of_pos_of_neg h.slope h.low,mul_pos_of_neg_of_neg hd h.low]
theorem facts (hm : vel p.make m=0) : m=(x,0) ∨ (0<det p.make m ∧ tr p.make m≠0) := by
  rcases h.all hm with he|rfl|rfl|rfl
  · left;exact he
  · exact .inr ⟨h.source_node.1,h.source_node.2.ne'⟩
  · exact .inr ⟨h.source_high.1,h.source_high.2.ne'⟩
  exact .inr ⟨h.sink.1,h.sink.2.ne⟩
theorem finite : ¬badFinite p.make := by
  rintro ⟨m,hm,hh⟩
  rcases h.facts hm with rfl|⟨hp,hq⟩
  · exact hh.elim h.saddle.ne (fun h₁ => h.saddle.not_gt h₁.1)
  exact hh.elim hp.ne' (fun hu=>hq hu.2)
theorem regular : p.make∈U := by
  apply (regular_iff _).mpr
  have hi := h.toModel.inf
  have hs : SimpleZeros p.make := fun _ hz he=>h.finite ⟨_,hz,.inl he⟩
  have ht : angularTag p.make=1 := ite_eq_right h.toModel.disc_neg.not_gt
  rintro (he|he|he|he)
  · exact h.finite he
  · exact hi he
  · obtain ⟨G,P,r,hP,hn⟩ := (Return.neutral_iff_return _).mp he
    obtain ⟨q,⟨hz,hd⟩,hh,_⟩ := FourCycles.periodic_orbit_mark hP.1
    rw [field_eval] at hz
    rw [field_trace,field_det] at hd
    have hu : 0<det p.make q := by linarith only [hd,sq_nonneg (tr p.make q)]
    have hv : tr p.make q≠0 := fun he=>h.finite ⟨q,hz,.inr ⟨hu,he⟩⟩
    exact Tests.line_clean h.flat h.lo.ne' h.hi.ne h.slope.ne' h.toModel.cp.ne hz hv _ hh _ _ hP hn
  exact line_free hi ht hs h.full h.flat (s:=(x,0)) rfl h.saddle
    (fun _ hz hd=>(h.facts hz).resolve_right (fun hu=>hd.not_gt hu.1)) he
end Ground

theorem Model.ground (h : Model p) (hg : p.g=0) (hz : vel p.make (x,0)=0)
    (hs : det p.make (x,0)<0) (hx : 0<x) (hm : vel p.make m=0) (hy : 0<m.2) (ht : 0<tr p.make m) :
    ∃u,Ground p x u m.2 := by
  let u := -p.d/p.q-x
  have he : p.d= -p.q*(x+u) := by unfold u;field_simp [h.lo.ne'];ring
  have hv := congrArg Prod.fst hz
  simp [vel,hom,Raw.make,he] at hv
  have hh : p.j=p.q*x*u := by linarith only [hv]
  have hb : p.q*x*(x-u)<0 := by simp [det,Raw.make,he] at hs;linarith only [hs]
  have hu := sub_neg.mp (neg_of_mul_neg_right hb (mul_pos h.lo hx).le)
  have hm' : m.1=0 := (mul_eq_zero.mp (by simpa [Raw.make,hg] using (rectangular p).xy hm)).resolve_right hy.ne'
  have hc := congrArg Prod.fst hm
  simp [vel,hom,Raw.make,hm'] at hc
  rw [axis_trace hg hm hy.ne'] at ht
  exact ⟨u,h,hg,hx,hu,hy,hh,he,by linarith only [hc],ht⟩
end Chambers.Fence.Crowd
