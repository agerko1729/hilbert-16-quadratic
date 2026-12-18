import Occupied261
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! Upper estimate via four centered families. In the presence of
two occupied marks we choose the clockwise one. This halves the
multiplicity without requiring a free action on unmarked fields. -/
open Function Set
noncomputable section
namespace Chambers.Affine
variable {f : Coeff} {p : Plane} {s : ℝ} {Q : ℕ∞ × ℕ∞ → Prop}

theorem clockwise_sign (hp : occupied f p) (hc : (jac f p).1.2 < 0) :
    0 < (jac f p).2.1 := by
  have h := (occupied_focus hp).2
  rw [←trace_jac,←determinant_jac] at h
  unfold trace determinant wedge at h
  by_contra! hn
  nlinarith only [h,mul_nonneg_of_nonpos_of_nonpos hc.le hn,
    sq_nonneg ((jac f p).1.1-(jac f p).2.2)]

/-- A second occupied mark exists if the marked nest does not
account for the entire count. -/
theorem second_mark (hn : (sizes f p).1 ≠ (sizes f p).2) :
    ∃ q ≠ p, occupied f q := by
  by_contra! he
  have same : (field f).cycles = (field f).nest p := by
    apply Subset.antisymm _ (fun _ h => h.1)
    intro G hG
    obtain ⟨q,hq,h⟩ := (FourCycles.disk_marks _).cover hG
    have he' : q = p := by by_contra neq; exact he q neq hq
    rwa [←he']
  exact hn (congrArg Set.encard same)

theorem has_clockwise (hp : occupied f p) (hn : (sizes f p).1 ≠ (sizes f p).2) :
    ∃ q, occupied f q ∧ 0 < (jac f q).2.1 := by
  obtain ⟨q,hneq,hq⟩ := second_mark hn
  rcases mul_neg_iff.mp (opposite hq hp hneq) with h | h
  · exact ⟨p,hp,clockwise_sign hp h.2⟩
  · exact ⟨q,hq,clockwise_sign hq h.1⟩

theorem orient_clockwise (hf : f ∈ U) (hp : occupied f p) (hb : 0 < (jac f p).2.1) :
    ∃ b : Bool, ∃ q, 0 < tr (orient (b,b) f) q ∧ CW (orient (b,b) f) q ∧
      sizes f p = sizes (orient (b,b) f) q := by
  rcases lt_or_gt_of_ne (occupied_trace hf hp) with ht | ht
  · have he := (sizes_neg f p).trans (sizes_reflect (-f) p)
    have ha := occupied_iff.2 (show (sizes (reflect (-f)) (flipY p)).2 ≠ 0 by
      rw [←he]; exact occupied_iff.1 hp)
    have htr : 0 < tr (reflect (-f)) (flipY p) := by
      rw [reflect_tr,negate_trace]; exact neg_pos.mpr ht
    have haxis : 0 < (jac (reflect (-f)) (flipY p)).2.1 := by
      rw [flip_axis]
      simp [jac] at hb ⊢
      linarith only [hb]
    exact ⟨true, flipY p, htr, CW.of_focus (occupied_focus ha).2 haxis, he⟩
  · exact ⟨false,p,ht,CW.of_focus (occupied_focus hp).2 hb,rfl⟩

def display (b : Bool × Bool) (y : sourceFields s Q) : U :=
  ⟨orient b y,(orient_regular b _).2 y.2.1⟩

theorem display_cont (b : Bool × Bool) : Continuous (display (s := s) (Q := Q) b) :=
  ((orient_cont b).comp continuous_subtype_val).subtype_mk _

theorem source_reach {x : U} (hp : occupied x p) (hs : sigma x = s) (hq : Q (sizes x p))
    {b : Bool × Bool} {q : Plane} (ht : 0 < tr (orient b x) q)
    (hc : CW (orient b x) q) (hsize : sizes x p = sizes (orient b x) q) :
    ∃ y : sourceFields s Q, ConnectedComponents.mk (display b y) = ConnectedComponents.mk x := by
  let g := orient b x
  have hocc : occupied g q := occupied_iff.2 (by rw [←hsize]; exact occupied_iff.1 hp)
  have he : Centered (center g q) := center_spec (occupied_focus hocc).1 ht
  have hj : JoinedIn U g (center g q) := center_joined ((orient_regular b _).2 x.2) ht
  have h₀ := hsize.trans (sizes_center ht)
  have ho : occupied (center g q) 0 := occupied_iff.2 (by rw [←h₀]; exact occupied_iff.1 hp)
  have hn : sigma (center g q) = s := (sigma_joined hj).symm.trans ((orient_sign b _).trans hs)
  let y : sourceFields s Q := ⟨center g q, hj.target_mem, hn, he, hc.center ht, ho, h₀ ▸ hq⟩
  have hm := orient_joined b hj
  rw [show orient b g = x.val from orient_twice b _] at hm
  exact ⟨y, (mk_eq_of_joined hm.joined_subtype).symm⟩

def emptySubset := {f : Coeff | f ∈ U ∧ (field f).cycles = ∅}
def equalCounts (n : ℕ∞ × ℕ∞) := n.1 = n.2
def unequalCounts (n : ℕ∞ × ℕ∞) := n.1 ≠ n.2
def emptyMap (x : emptySubset) : U := ⟨x.val,x.2.1⟩
theorem emptyMap_cont : Continuous emptyMap := continuous_subtype_val.subtype_mk _

abbrev CenteredComponents (σ : ℝ) (Q : ℕ∞ × ℕ∞ → Prop) :=
  ConnectedComponents (sourceFields σ Q)
abbrev BothSigns (Q : ℕ∞ × ℕ∞ → Prop) :=
  CenteredComponents 1 Q ⊕ CenteredComponents (-1) Q

def bothMap (b : Bool × Bool) : BothSigns Q → ConnectedComponents U :=
  Sum.elim (display_cont b).connectedComponentsMap (display_cont b).connectedComponentsMap

theorem both_reach {x : U} (hp : occupied x p) (hq : Q (sizes x p))
    {b : Bool × Bool} {q : Plane} (ht : 0 < tr (orient b x) q)
    (hc : CW (orient b x) q) (hsize : sizes x p = sizes (orient b x) q) :
    ∃ c : BothSigns Q, bothMap b c = ConnectedComponents.mk x := by
  have hh : sigma x.val = 1 ∨ sigma x.val = -1 := by
    unfold sigma
    split_ifs <;> simp
  rcases hh with hh | hh
  · obtain ⟨y,he⟩ := source_reach hp hh hq ht hc hsize
    refine ⟨.inl (ConnectedComponents.mk y),?_⟩
    simp only [bothMap,Sum.elim_inl,Continuous.connectedComponentsMap_mk,he]
  · obtain ⟨y,he⟩ := source_reach hp hh hq ht hc hsize
    refine ⟨.inr (ConnectedComponents.mk y),?_⟩
    simp only [bothMap,Sum.elim_inr,Continuous.connectedComponentsMap_mk,he]

abbrev Expansion := ConnectedComponents emptySubset ⊕
  ((Bool × Bool) × BothSigns equalCounts) ⊕ (Bool × BothSigns unequalCounts)

def expand : Expansion → ConnectedComponents U
  | .inl c => emptyMap_cont.connectedComponentsMap c
  | .inr (.inl (b,c)) => bothMap b c
  | .inr (.inr (b,c)) => bothMap (b,b) c

/-- No assumption of finiteness or local constancy for the cycle count. -/
theorem expand_surjective : Surjective expand := by
  intro c
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
  by_cases hh : (field x.val).cycles = ∅
  · let y : emptySubset := ⟨x.val,x.2,hh⟩
    exact ⟨.inl (ConnectedComponents.mk y), emptyMap_cont.connectedComponentsMap_mk _⟩
  obtain ⟨p,hp⟩ := cycle_occupied (Set.nonempty_iff_ne_empty.2 hh)
  by_cases he : ∃ p, occupied x.val p ∧ equalCounts (sizes x.val p)
  · obtain ⟨p,hp,he⟩ := he
    obtain ⟨b,q,htr,hcw,hs⟩ := orient_source x.property hp
    obtain ⟨c,hc⟩ := both_reach hp he htr hcw hs
    exact ⟨.inr (.inl (b,c)),hc⟩
  · have hn : ∀ p, occupied x.val p → unequalCounts (sizes x.val p) :=
      fun q hq h => he ⟨q,hq,h⟩
    obtain ⟨p,hp,hb⟩ := has_clockwise hp (hn _ hp)
    obtain ⟨b,q,htr,hcw,hs⟩ := orient_clockwise x.property hp hb
    obtain ⟨c,hc⟩ := both_reach hp (hn _ hp) htr hcw hs
    exact ⟨.inr (.inr (b,c)),hc⟩

def countEmpty : Cardinal := Cardinal.mk (ConnectedComponents emptySubset)
def countOne (σ : ℝ) : Cardinal := Cardinal.mk (CenteredComponents σ equalCounts)
def countTwo (σ : ℝ) : Cardinal := Cardinal.mk (CenteredComponents σ unequalCounts)

theorem marked_upper : B2 ≤ countEmpty + 4*(countOne 1 + countOne (-1)) +
    2*(countTwo 1 + countTwo (-1)) := by
  have h := Cardinal.mk_le_of_surjective expand_surjective
  unfold Expansion BothSigns at h
  simp only [Cardinal.mk_sum,Cardinal.mk_prod,Cardinal.lift_id,Cardinal.mk_bool] at h
  unfold B2 countEmpty countOne countTwo
  rw [show (4:Cardinal) = 2*2 by norm_num,add_assoc]
  exact h

theorem upper_261_of_families (e : countEmpty ≤ 39)
    (p₁ : countOne 1 ≤ 13) (m₁ : countOne (-1) ≤ 34)
    (p₂ : countTwo 1 ≤ 9) (m₂ : countTwo (-1) ≤ 8) : B2 ≤ 261 := by
  refine marked_upper.trans ?_
  calc
    _ ≤ (39:Cardinal.{0}) + 4 * (13+34) + 2 * (9+8) := by gcongr
    _ = 261 := by norm_num

end Chambers.Affine
