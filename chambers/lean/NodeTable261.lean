import NodeAxis261
import Config261
import Reflect261

/-!
# The six real-node patches and their profiles

This module concerns fields with exactly one affine positive index,
a real source or sink. It does not assume that arbitrary foci can
be deformed to nodes.
-/
open Set
noncomputable section
namespace Chambers.Node

def Negative (t : ℤ) (n : ℕ) := (fun f : Coeff => -f) '' Locus t n

theorem negative_iff {t : ℤ} {n : ℕ} {f : Coeff} :
    f ∈ Negative t n ↔ -f ∈ Locus t n := by
  constructor
  · rintro ⟨g,hg,rfl⟩; simpa using hg
  · intro h; exact ⟨-f,h,neg_neg f⟩

def algebraic : Set Coeff :=
  {f | ¬badInfinity f ∧ ((∃ p, At f p) ∨ ∃ p, At (-f) p)}

def regions : Fin 6 → Set Coeff :=
  ![Locus (-2) 3,Locus 0 1,Locus 0 3,Negative (-2) 3,Negative 0 1,Negative 0 3]

def signatures : Fin 6 → Profile :=
  ![(3,3,1,0),(1,1,1,0),(3,1,1,0),(3,3,0,1),(1,1,0,1),(3,1,0,1)]

theorem neg_infinity {f : Coeff} (h : ¬badInfinity f) : ¬badInfinity (-f) := by
  intro he
  exact h (by simpa only [neg_one_smul,neg_neg] using scale_badInfinity (-1:ℝ) he)

theorem neg_vel (f : Coeff) (p : Plane) : vel (-f) p = -vel f p := by
  simpa [vel] using smul_hom (-1:ℝ) f p 1

theorem neg_tr (f : Coeff) (p : Plane) : tr (-f) p = -tr f p := by
  simpa using smul_tr (-1:ℝ) f p

theorem neg_det (f : Coeff) (p : Plane) : det (-f) p = det f p := by
  simpa using smul_det (-1:ℝ) f p

def swapSign (r : Profile) : Profile := (r.1,r.2.1,r.2.2.2,r.2.2.1)

theorem neg_profile (f : Coeff) : profile (-f) = swapSign (profile f) := by
  have hd : delta (-f) = delta f := by simp [delta,Binary.delta]; ring
  have ha : angularTag (-f) = angularTag f := by
    change (if 0 < delta (-f) then 3 else 1) = if 0 < delta f then 3 else 1
    rw [hd]
  have hs : Zeros.saddles (-f) = Zeros.saddles f := by ext; simp [Zeros.saddles,zeros,neg_det,neg_vel]
  have hp : Zeros.sources (-f) = Zeros.sinks f := by
    ext; simp [Zeros.sources,Zeros.sinks,zeros,neg_det,neg_vel,neg_tr]
  have hn : Zeros.sinks (-f) = Zeros.sources f := by
    ext; simp [Zeros.sources,Zeros.sinks,zeros,neg_det,neg_vel,neg_tr]
  simp [profile,swapSign,Zeros.counts,ha,hs,hp,hn]

theorem At.sources {f : Coeff} {p : Plane} (h : At f p) : Zeros.sources f = {p} := by
  ext z
  change (vel f z = 0 ∧ 0 < det f z ∧ 0 < tr f z) ↔ z = p
  constructor
  · rintro ⟨hz,hd,_⟩
    by_contra he
    exact hd.not_gt (h.2.2.2.2 z hz he)
  · rintro rfl; exact ⟨h.1,h.2.1,h.2.2.1⟩

theorem At.sinks {f : Coeff} {p : Plane} (h : At f p) : Zeros.sinks f = ∅ := by
  ext z
  simp only [mem_empty_iff_false,iff_false]
  rintro ⟨hz,hd,ht⟩
  by_cases he : z = p
  · exact ht.not_gt (he.symm ▸ h.2.2.1)
  · exact hd.not_gt (h.2.2.2.2 z hz he)

theorem source_profile {t : ℤ} {n : ℕ} {f : Coeff} (h : f ∈ Locus t n) :
    profile f = (n,(1-t).toNat,1,0) := by
  obtain ⟨p,hp⟩ := h.2.2.2
  have he := hp.count ((infinity_regular_iff _).mp h.1).1
  rw [h.2.1] at he
  have hs : (Zeros.saddles f).ncard = (1-t).toNat := by omega
  simp [profile,Zeros.counts,h.2.2.1,hs,hp.sources,hp.sinks]

theorem sink_profile {t : ℤ} {n : ℕ} {f : Coeff} (h : f ∈ Negative t n) :
    profile f = (n,(1-t).toNat,0,1) := by
  obtain ⟨g,hg,rfl⟩ := h
  simp [neg_profile,source_profile hg,swapSign]

theorem profile_region {i : Fin 6} {f : Coeff} (h : f ∈ regions i) :
    profile f = signatures i := by
  fin_cases i
  · exact source_profile h
  · exact source_profile h
  · exact source_profile h
  · exact sink_profile h
  · exact sink_profile h
  · exact sink_profile h

theorem signatures_inj : Function.Injective signatures := by decide

theorem source_cases {f : Coeff} {p : Plane} (hi : ¬badInfinity f) (hp : At f p) :
    f ∈ Locus (-2) 3 ∨ f ∈ Locus 0 1 ∨ f ∈ Locus 0 3 := by
  have he := hp.count ((infinity_regular_iff _).mp hi).1
  rcases leadingTag_cases f with hl|hl|hl
  · exact .inl ⟨hi,hl,ite_eq_left (negative_delta_pos f hl),p,hp⟩
  · rcases angularTag_cases f with ha|ha
    · exact .inr (.inl ⟨hi,hl,ha,p,hp⟩)
    · exact .inr (.inr ⟨hi,hl,ha,p,hp⟩)
  · omega

theorem covered {f : Coeff} (h : f ∈ algebraic) : ∃ i, f ∈ regions i := by
  obtain ⟨hi,⟨p,hp⟩|⟨p,hp⟩⟩ := h
  · rcases source_cases hi hp with h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · rcases source_cases (neg_infinity hi) hp with h|h|h
    · exact ⟨3,negative_iff.mpr h⟩
    · exact ⟨4,negative_iff.mpr h⟩
    · exact ⟨5,negative_iff.mpr h⟩

theorem region_sub (i : Fin 6) : regions i ⊆ algebraic := by
  have ha (t : ℤ) (n : ℕ) : Locus t n ⊆ algebraic := by
    intro f hf; exact ⟨hf.1,.inl hf.2.2.2⟩
  have hb (t : ℤ) (n : ℕ) : Negative t n ⊆ algebraic := by
    rintro f ⟨g,hg,rfl⟩
    exact ⟨neg_infinity hg.1,.inr (by simpa using hg.2.2.2)⟩
  fin_cases i
  · exact ha _ _
  · exact ha _ _
  · exact ha _ _
  · exact hb _ _
  · exact hb _ _
  · exact hb _ _

theorem region_path (i : Fin 6) : IsPathConnected (regions i) := by
  fin_cases i
  · exact three_saddles
  · exact one_direction
  · exact three_directions
  · exact three_saddles.image continuous_neg
  · exact one_direction.image continuous_neg
  · exact three_directions.image continuous_neg

theorem joined {f g : Coeff} (hf : f ∈ algebraic) (hg : g ∈ algebraic)
    (h : profile f = profile g) : JoinedIn algebraic f g := by
  obtain ⟨i,hi⟩ := covered hf
  obtain ⟨j,hj⟩ := covered hg
  rw [profile_region hi,profile_region hj] at h
  have he := signatures_inj h
  subst j
  exact ((region_path i).joinedIn f hi g hj).mono (region_sub i)

end Chambers.Node
