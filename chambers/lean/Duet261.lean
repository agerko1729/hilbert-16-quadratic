import EmptySingle261

/-! A pair of marks with opposite stability. All other finite
zeros are saddles. The directed secant is normalized by a path
of direct affine similarities. -/
open Set
noncomputable section
namespace Chambers.Duet
open Chambers.Affine Wheel
variable {f g : Coeff} {p q : Plane} {M : Matrix2} {u : Plane}

structure Pair (f : Coeff) (p q : Plane) : Prop where
  source : p ∈ Zeros.sources f
  sink : q ∈ Zeros.sinks f
  other : ∀ v ∈ zeros f, v ≠ p → v ≠ q → det f v < 0

def L : Plane := (-1,0)
def R : Plane := (1,0)

theorem find (hf : f ∈ U) (hs : (Zeros.sources f).ncard = 1) (ht : (Zeros.sinks f).ncard = 1) :
    ∃ p q, Pair f p q := by
  obtain ⟨p,hp⟩ := ncard_eq_one.mp hs
  obtain ⟨q,hq⟩ := ncard_eq_one.mp ht
  refine ⟨p,q,by simp [hp],by simp [hq],?_⟩
  intro r hr hne hne'
  rcases lt_or_gt_of_ne (simple_of_mem hf _ hr) with h|h
  · exact h
  rcases lt_or_gt_of_ne (trace_ne_zero hf _ hr h) with h'|h'
  · have hh : r ∈ Zeros.sinks f := ⟨hr,h,h'⟩
    simp [hq,hne'] at hh
  have hh : r ∈ Zeros.sources f := ⟨hr,h,h'⟩
  simp [hp,hne] at hh

theorem Pair.distinct (h : Pair f p q) : q ≠ p := by
  rintro rfl; exact h.source.2.2.not_gt h.sink.2.2

theorem Pair.positive (h : Pair f p q) {s : Plane} (hs : vel f s = 0) (hd : 0 ≤ det f s) :
    s = p ∨ s = q := by
  by_contra! he
  exact (h.other s hs he.1 he.2).not_ge hd

theorem Pair.finite (h : Pair f p q) : ¬badFinite f := by
  rintro ⟨s,hs,hd|⟨hd,ht⟩⟩
  · rcases h.positive hs hd.ge with rfl|rfl
    · exact h.source.2.1.ne' hd
    exact h.sink.2.1.ne' hd
  rcases h.positive hs hd.le with rfl|rfl
  · exact h.source.2.2.ne' ht
  exact h.sink.2.2.ne ht

theorem Pair.sources (h : Pair f p q) : Zeros.sources f = {p} := by
  ext s
  constructor
  · intro he
    rcases h.positive he.1 he.2.1.le with rfl|rfl
    · rfl
    exact (he.2.2.not_gt h.sink.2.2).elim
  rintro rfl; exact h.source

theorem Pair.sinks (h : Pair f p q) : Zeros.sinks f = {q} := by
  ext s
  constructor
  · intro he
    rcases h.positive he.1 he.2.1.le with rfl|rfl
    · exact (he.2.2.not_gt h.source.2.2).elim
    rfl
  rintro rfl; exact h.sink

theorem Pair.push (h : Pair f p q) (hm : Pushes M u f g) : Pair g (act M p+u) (act M q+u) := by
  have hs (p : Plane) := hm.eigenvalues p
  refine ⟨⟨(frame_zeros hm p).mpr h.source.1,(hs p).2.symm ▸ h.source.2.1,(hs p).1.symm ▸ h.source.2.2⟩,
    ⟨(frame_zeros hm q).mpr h.sink.1,(hs q).2.symm ▸ h.sink.2.1,(hs q).1.symm ▸ h.sink.2.2⟩,?_⟩
  intro r hr hp hq
  obtain ⟨s,rfl⟩ := surj_frame hm r
  rw [(hm.eigenvalues _).2]
  exact h.other s ((frame_zeros hm _).mp hr) (fun he => hp (by rw [he])) (fun he => hq (by rw [he]))

theorem Pair.left (h : Pair f p q) (hd : 0 < determinant M)
    (ht : 0 < tr (leftPair f M) p) (ht' : tr (leftPair f M) q < 0) :
    Pair (leftPair f M) p q := by
  have he := Node.left_zeros hd.ne' f
  have hp (s : Plane) (hs : 0 < det f s) : 0 < det (leftPair f M) s := by
    rw [SaddleForm.det_left]; exact mul_pos hd hs
  refine ⟨⟨he.symm.subset h.source.1,hp _ h.source.2.1,ht⟩,
    ⟨he.symm.subset h.sink.1,hp _ h.sink.2.1,ht'⟩,?_⟩
  intro r hr h₁ h₂
  rw [SaddleForm.det_left]
  exact mul_neg_of_pos_of_neg hd (h.other _ (he.subset hr) h₁ h₂)

theorem Pair.normalize (h : Pair f p q) (hf : f ∈ U) : ∃ g, JoinedIn U f g ∧ Pair g L R := by
  let v := q-p
  let r := 2 / Affine.sq v
  let M : Matrix2 := ((r*v.1,-r*v.2),(r*v.2,r*v.1))
  let u := L-act M p
  have hv : 0 < Affine.sq v := sq_pos (sub_ne_zero.mpr h.distinct)
  have hr : 0 < r := div_pos two_pos hv
  have hd : 0 < determinant M := by
    rw [show determinant M = r^2*Affine.sq v by simp [M,determinant,wedge,Affine.sq]; ring]
    exact mul_pos (sq_pos_of_pos hr) hv
  have hm := change_spec M u f hd.ne'
  refine ⟨_,hm.joined hd hf,?_⟩
  have he : act M v = (2,0) := by
    rw [show act M v = (r*Affine.sq v,0) by ext <;> simp [act,M,Affine.sq] <;> ring,
      show r*Affine.sq v = 2 from div_mul_cancel₀ _ hv.ne']
  have ha : act M p+u = L := by unfold u; abel
  have hb : act M q+u = R := by
    rw [show act M q+u = act M v+L by unfold v u; rw [act_sub]; abel,he]
    norm_num [L,R]
  rw [←ha,←hb]
  exact h.push hm

theorem Pair.coeffs (h : Pair f L R) : f 1 = 0 ∧ f 7 = 0 ∧ f 3 = -f 0 ∧ f 9 = -f 6 := by
  have ha : vel f L = 0 := h.source.1
  have hb : vel f R = 0 := h.sink.1
  have h₁ := congrArg Prod.fst ha
  have h₂ := congrArg Prod.snd ha
  have h₃ := congrArg Prod.fst hb
  have h₄ := congrArg Prod.snd hb
  simp [vel,hom,L,R] at h₁ h₂ h₃ h₄
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end Chambers.Duet
