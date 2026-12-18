import PivotCases261
import WheelMulti261

/-! A finite selection of compactified tracks still winds
completely around the pivot. Only equatorial vertices are used
in the application. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Sense
variable {f : Coeff} {N : Network f} {z : ℝ → Space} {a b c : Space} {S K : Set Space}

theorem disk_injective : InjOn (Prod.fst : Space → Plane) disk := by
  intro p hp q hq he
  refine Prod.ext he ?_
  have hh := hp.1
  rw [he] at hh
  nlinarith only [hh,hq.1,hp.2,hq.2]

theorem sphere_arc (h : N.Track a b z) : IsCompact (insert a (insert b (range z))) := by
  let S := insert a (insert b (range z))
  have hu : S ⊆ disk := by
    rintro _ (rfl|rfl|⟨t,rfl⟩)
    · exact (N.isSaddle h.left).1
    · exact (N.isSaddle h.right).1
    exact h.orbit.mem _
  have he : S = disk ∩ (Prod.fst ⁻¹' (Prod.fst '' S)) := by
    ext p
    refine ⟨fun hp => ⟨hu hp,mem_image_of_mem _ hp⟩,?_⟩
    rintro ⟨hp,q,hq,he⟩
    exact disk_injective (hu hq) hp he ▸ hq
  change IsCompact S
  rw [he]
  apply disk_compact.inter_right
  apply IsClosed.preimage continuous_fst
  unfold S
  rw [image_insert_eq,image_insert_eq,←range_comp]
  exact (arc_compact (continuous_fst.comp h.orbit.cont) ((continuous_fst.tendsto _).comp h.start)
    ((continuous_fst.tendsto _).comp h.stop)).isClosed

structure STrack (N : Network f) (a b : Space) (S : Set Space) : Prop where
  size : IsCompact S
  sub : S ⊆ N.support
  curve : ∀ q ∈ S, q ∉ N.knots → ∃ i j z, N.Track i j z ∧ range z ⊆ S ∧ q ∈ range z
  climb : ∀ F : Space → ℝ, (∀ q ∈ S, ContinuousAt F q) →
    (∀ i j z, N.Track i j z → range z ⊆ S → StrictMono (F ∘ z)) → F a < F b

theorem single_track (h : N.Track a b z) : STrack N a b (insert a (insert b (range z))) := by
  have ha := N.knot_mem h.left
  have hb := N.knot_mem h.right
  have hi : range z ⊆ insert a (insert b (range z)) := fun _ h => .inr (.inr h)
  refine ⟨sphere_arc h,?_,?_,?_⟩
  · rintro _ (rfl|rfl|⟨t,rfl⟩)
    · exact ha
    · exact hb
    exact N.track_mem h t
  · rintro _ (rfl|rfl|ht) hn
    · exact (hn h.left).elim
    · exact (hn h.right).elim
    exact ⟨_,_,_,h,hi,ht⟩
  intro F hc hm
  exact ends_lt (hm _ _ _ h hi) ((hc _ (.inl rfl)).tendsto.comp h.start)
    ((hc _ (.inr (.inl rfl))).tendsto.comp h.stop)

theorem STrack.next (h : STrack N a b S) (k : STrack N b c K) : STrack N a c (S ∪ K) := by
  refine ⟨h.size.union k.size,union_subset h.sub k.sub,?_,?_⟩
  · rintro q (hq|hq) hn
    · obtain ⟨i,j,z,hz,ht,he⟩ := h.curve q hq hn
      exact ⟨i,j,z,hz,ht.trans subset_union_left,he⟩
    obtain ⟨i,j,z,hz,ht,he⟩ := k.curve q hq hn
    exact ⟨i,j,z,hz,ht.trans subset_union_right,he⟩
  intro F hc hm
  exact (h.climb F (fun q hq => hc q (.inl hq))
    (fun i j z hz ht => hm i j z hz (ht.trans subset_union_left))).trans
    (k.climb F (fun q hq => hc q (.inr hq)) (fun i j z hz ht => hm i j z hz (ht.trans subset_union_right)))

theorem spherical_tracks (h : Relation.TransGen (graphOn f N.knots) a b) : ∃ K, STrack N a b K := by
  induction h with
  | single h =>
    obtain ⟨z,hz⟩ := N.witness h
    exact ⟨_,single_track hz⟩
  | tail _ h ih =>
    obtain ⟨K,hK⟩ := ih
    obtain ⟨z,hz⟩ := N.witness h
    exact ⟨_,hK.next (single_track hz)⟩

theorem STrack.ray (hK : STrack N a a K) {v p : Plane} (h : N.Pivot p) (hv : v ≠ 0) :
    ∃ q ∈ K, ∃ t : ℝ, 0 < t ∧ vector p q = t • v := by
  by_contra! hn
  let F := fun q => Network.sense f p * stereographic v (vector p q)
  have hg (q : Space) (hq : q ∈ K) : 0 < gap v (vector p q) :=
    gap_pos hv (h.vector_ne (hK.sub hq)) (fun ⟨t,ht,he⟩ => hn _ hq t ht he)
  have hc : Continuous (vector p) := by unfold vector; fun_prop
  apply lt_irrefl (F a)
  apply hK.climb F (fun q hq => continuousAt_const.mul ((stereo_cont (hg _ hq).ne').comp hc.continuousAt))
  intro i j z e hk
  apply strictMono_of_deriv_pos
  intro t
  have hq := hk (mem_range_self t)
  have hu := h.vector_ne (hK.sub hq)
  have ht := stereo_rate (u:=vector p ∘ z) (Sense.orbit e.orbit h.zero hu) hv hu (hg _ hq).ne'
  have he : HasDerivAt (F ∘ z)
      ((Network.sense f p*speed f p (z t)) / Affine.sq (vector p (z t)) *
        length v (vector p (z t)) / gap v (vector p (z t))) t :=
    (ht.const_mul (Network.sense f p)).congr_deriv (by simp only [Function.comp_apply,β]; ring)
  rw [he.deriv]
  exact div_pos (mul_pos (div_pos (h.turning e t) (sq_pos hu))
    (Real.sqrt_pos.mpr (mul_pos (sq_pos hv) (sq_pos hu)))) (hg _ hq)

end Chambers.Wheel
