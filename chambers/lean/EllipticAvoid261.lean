import EllipticNear261

/-! A finite family of exceptional turn times can all be
made regular (or put strictly beyond the zero-trace time)
without changing the initial leading pair. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Node.Elliptic
open Chambers.Affine Wheel
variable {f g : Coeff} {a b t : ℝ}

def Often (f : Coeff) (P : Coeff → Prop) :=
  ∃ᶠ G in 𝓝 f, vel G 0=0 ∧ Unfold.same G f ∧ P G

def Free (f : Coeff) := tr f 0<0 ∨ f ∈ U

theorem weak_often (hv : vel f 0=0) (he : tr f 0=0) : Often f Free := by
  have hl : Tendsto (bias f) (𝓝[<] (0:ℝ)) (𝓝 f) := by
    simpa [bias_zero] using ((bias_cont f).tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Iio (0:ℝ)))
  intro hn
  obtain ⟨d,hd,hh⟩ := (eventually_mem_nhdsWithin.and (hl.eventually hn)).exists
  apply hh
  refine ⟨by simp [bias_vel,hv],fun _ => by simp [hom,bias],.inl ?_⟩
  rw [bias_tr,he,zero_add];exact mul_neg_of_pos_of_neg two_pos hd

theorem strong_often (hs : Source f 0) (hi : ¬badInfinity f) (hc : ¬circuit f) : Often f Free :=
  (Unfold.centered hs.goodFinite hi hc hs.1 hs.2.2.1.ne').mono fun _ hx => ⟨hx.2.1,hx.2.2,.inr hx.1⟩

theorem negative_often (hv : vel f 0=0) (he : tr f 0<0) : Often f Free :=
  fun hn => hn.self_of_nhds ⟨hv,fun _ => rfl,.inl he⟩

theorem Launch.often (h : Launch a b f) (ht : 0<t) : Often (F a b f t) Free := by
  have hv : vel (F a b f t) 0=0 := by rw [F,SaddleForm.vel_left,h.rotor.base,act_zero]
  rcases lt_trichotomy t (reachTime a b f) with hr|hr|hr
  · exact strong_often (h.lower hr) (h.infinity t).1 (h.no_circuit ⟨ht,hr.le⟩)
  · exact weak_often hv (by rw [hr,h.at_end])
  apply negative_often hv
  rw [h.value];exact mul_neg_of_pos_of_neg (sub_pos.mpr hr) h.falls

theorem Often.left {P : Coeff → Prop} (h : Often f P) (A : Matrix2) (Q : Coeff → Prop)
    (hq : ∀ g, P g → Q (leftPair g A)) : Often (leftPair f A) Q := by
  have hc : Continuous (fun G => leftPair G A) := SaddleForm.left_cont continuous_id continuous_const
  intro hn
  obtain ⟨G,⟨hv,hs,hh⟩,hn⟩ := (h.and_eventually ((hc.tendsto f).eventually hn)).exists
  have hz : vel (leftPair G A) 0=0 := by rw [SaddleForm.vel_left,hv,act_zero]
  exact hn ⟨hz,same_left hs A,hq G hh⟩

theorem Often.back {P : Coeff → Prop} {A : Matrix2} (h : Often (leftPair f A) P)
    (hd : determinant A≠0) : Often f (fun g => P (leftPair g A)) := by
  have hu := h.left (inv A) (fun g => P (leftPair g A))
    (fun g hg => by rw [(left_inv A g hd).2];exact hg)
  rw [(left_inv A f hd).1] at hu
  exact hu

theorem Launch.clearable (h : Launch a b f) (ht : 0<t) :
    ∃ᶠ g in 𝓝 f, Launch a b g ∧ Unfold.same g f ∧ clears a b t g := by
  have he : Often f (clears a b t) := Often.back (h.often ht) (detM_pos h.definite t).ne'
  exact (he.and_eventually h.near).mono fun g ⟨⟨hv,hs,hc⟩,hb⟩ => ⟨hb hv (same_factor hs h.factor),hs,hc⟩

theorem Launch.avoid (h : Launch a b f) {S : Set ℝ} (hS : S.Finite) :
    ∃ g, Launch a b g ∧ Unfold.same g f ∧ JoinedIn U f g ∧ ∀ t ∈ S, 0<t → clears a b t g := by
  induction S,hS using Set.Finite.induction_on with
  | empty => exact ⟨f,h,fun _ => rfl,JoinedIn.refl h.regular,by simp⟩
  | @insert t T _ hT ih =>
    obtain ⟨g,hg,hs,hj,hv⟩ := ih
    by_cases ht : 0<t
    swap
    · refine ⟨g,hg,hs,hj,?_⟩
      intro s hS hs
      exact hv s (hS.resolve_left (fun he => ht (he ▸ hs))) hs
    have he : ∀ᶠ G in 𝓝 g, ∀ s ∈ T, 0<s → clears a b s G := by
      apply hT.eventually_all.mpr
      intro s hS
      by_cases hh : 0<s
      · exact (hv s hS hh).near.mono fun _ h _ => h
      exact Eventually.of_forall fun _ h => (hh h).elim
    obtain ⟨G,⟨hG,hL,hk⟩,hj',hh⟩ := ((hg.clearable ht).and_eventually
      ((Duet.Hyper.near_join hg.regular).and he)).exists
    refine ⟨G,hG,fun p => (hL p).trans (hs p),hj.trans hj',?_⟩
    rintro s (rfl|hs) ht
    · exact hk
    exact hh s hs ht

end Chambers.Node.Elliptic
