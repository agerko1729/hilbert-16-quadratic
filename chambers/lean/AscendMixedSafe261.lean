import AscendMixedExclusion261
import AscendWells261
import AscendApex261

/-! In the saturated larger saddle chart, any circuit lies
on the opposite side. If a second nest is occupied the
coefficient vector is automatically regular. -/
open Set
noncomputable section
namespace Chambers.Ascend
open FourCycles (Params)
open Bautin (model)
open Bautin.Sky
variable {p : Params} {m z : Plane} {b : FourCycles.Positive.Profile}

theorem Well.free_of_flight (h : Well p m) (hp : Pure (model p)) (hd : Descends p m) :
    ¬Nonempty (Flight p) := by
  obtain ⟨x,hx,hg⟩ := hd
  rintro ⟨u⟩
  exact h.excludes (h.region.finite_fixed hp) hx hg u

theorem LargerSide.circuit_emits (w : LargerSide p) (hf : Pure (model p)) (hc : circuit (model p)) :
    Nonempty (Flight p) ∨ Nonempty (Flight p.flipped) := by
  have hu := w.upper hf
  have hu' := hu.mirror w.hp hf
  obtain ⟨N⟩ := network_of_circuit hc
  obtain ⟨v,hv⟩ := N.inhabit
  have he := hf.boundary (N.isSaddle hv)
  obtain ⟨M,hM⟩ := Bautin.Sky.mirrored w.hp hv he
  rcases lt_trichotomy v.1.2 0 with hl|hl|hl
  · exact .inr (hu'.flight (hu'.west_of_north hM ⟨by simp [he],neg_pos.mpr hl,M.isSaddle hM⟩))
  · rcases yaxis v (N.isSaddle hv).1 he hl with rfl|rfl
    · exact .inl (hu.flight hv)
    exact .inr (hu'.flight (N:=M) (by simpa [east,west] using hM))
  exact .inl (hu.flight (hu.west_of_north hv ⟨he,hl,N.isSaddle hv⟩))

theorem FullBox.mirror_clear (h : FullBox p b) (w : LargerSide p) (hh : Short p)
    (hm : z∈p.flipped.field.marks) (hy : 0<z.2) : ¬Nonempty (Flight p.flipped) := by
  have he := ((FourCycles.disk_marks _).subset_good hm).1
  exact (h.lower_well w hh he hy).free_of_flight (w.pure_back (h.pure w hh)) (h.back_descends hm hy)

theorem Stack.larger_pure (s : Stack p m) (w : LargerSide p) (hb : 0≤p.β) : Pure (model p) := by
  obtain ⟨_,h⟩ := s.full_box w hb
  exact h.pure w (s.full_short w hb h)

theorem Stack.larger_well (s : Stack p m) (w : LargerSide p) (hb : 0≤p.β) : Well p m := by
  obtain ⟨_,h⟩ := s.full_box w hb
  exact h.upper_well w (s.full_short w hb h) s.low.zero (s.larger_mark w).le

theorem Stack.no_upper (s : Stack p m) (w : LargerSide p) (hb : 0≤p.β) : ¬Nonempty (Flight p) :=
  (s.larger_well w hb).free_of_flight (s.larger_pure w hb) (s.descends w hb)

theorem Stack.only_back (s : Stack p m) (w : LargerSide p) (hb : 0≤p.β)
    (hc : circuit (model p)) : Nonempty (Flight p.flipped) :=
  (w.circuit_emits (s.larger_pure w hb) hc).resolve_left (s.no_upper w hb)

theorem four_occupied (hp : p.saddleRange) (hc : p.field.cycles.encard=4) :
    ∃ a∈p.flipped.field.marks, 0<a.2 := by
  obtain ⟨a,b,hn,he,_⟩ := (FourCycles.theorem_1_1 p.field).2.2 hc
  have hf : Binest.Twins (model p) := by
    change ∃ a b, a∈(field (model p)).marks ∧ b∈(field (model p)).marks ∧ a≠b
    rw [model_field,he]
    exact ⟨a,b,by simp,by simp,hn⟩
  have hr : Chart.Rect (model p) := by simp [Chart.Rect,model]
  obtain ⟨_,z,_,hz,_,hy⟩ := Binest.output hf hr
  change z∈(field (model p)).marks at hz
  rw [model_field] at hz
  have ht := (p.flipConjugacy hp.1.ne').mark hz
  have hv : 0<(p.flipPoint z).2 := div_pos (neg_pos.mpr hy) hp.1
  exact ⟨_,ht,hv⟩

theorem Stack.dual_regular (s : Stack p m) (w : LargerSide p) (hb : 0≤p.β)
    (hm : z∈p.flipped.field.marks) (hy : 0<z.2) : model p∈U := by
  obtain ⟨_,h⟩ := s.full_box w hb
  exact s.full_regular w hb (fun hc => h.mirror_clear w (s.full_short w hb h) hm hy (s.only_back w hb hc))

theorem Stack.four_regular (s : Stack p m) (w : LargerSide p) (hb : 0≤p.β)
    (hc : p.field.cycles.encard=4) : model p∈U := by
  obtain ⟨_,hm,hy⟩ := four_occupied w.hp hc
  exact s.dual_regular w hb hm hy

end Chambers.Ascend
