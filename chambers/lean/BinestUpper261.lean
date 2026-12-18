import BinestTransfer261

/-! At most two centered clockwise-source components
with one direction and leading degree zero, at most one
such component with three directions. -/
open Set Function
noncomputable section
namespace Chambers.Binest
open Chambers.Affine
variable {s : ℝ}
abbrev Fields (s : ℝ) := sourceFields s unequalCounts

theorem Data.Valid.sense {w : Data} {t : ℝ} (h : w.Valid t) :
    0 < w.slope ↔ w.q < 0 ∧ ¬ w.P < 0 := by
  have hp := left_ne_zero_of_mul h.orient.ne'
  constructor
  · intro he
    rcases mul_pos_iff.mp he with he|he
    · exact ⟨neg_pos.mp he.1,he.2.not_gt⟩
    unfold Data.P at he
    linarith only [he.1,he.2]
  rintro ⟨hn,he⟩
  exact mul_pos (neg_pos.mpr hn) (lt_of_le_of_ne (le_of_not_gt he) hp.symm)

theorem Charted.join {x y : Fields s} {w v : Data} {t u : ℝ}
    (h : Charted x w t) (h' : Charted y v u) (he : w.P<0 ↔ v.P<0) :
    JoinedIn U x.val y.val := by
  have hq : w.q<0 ↔ v.q<0 := by rw [←h.sign,←h'.sign,x.2.2.1,y.2.2.1]
  have hh : 0<w.slope ↔ 0<v.slope := by rw [h.band.valid.sense,h'.band.valid.sense,hq,he]
  have hu := sector h.band h'.band ⟨hq,he⟩ h.regular h'.regular
  have hv : JoinedIn U (w.placed t) (v.placed u) := by
    unfold Data.placed
    by_cases ha : 0 < w.slope
    · rw [ite_eq_left ha,ite_eq_left (hh.mp ha)]
      exact orient_joined (false,true) hu
    rw [ite_eq_right ha,ite_eq_right (mt hh.mpr ha)]
    exact hu
  exact (h.joined.trans hv).trans h'.joined.symm

theorem same_component {x y : Fields s} (h : JoinedIn U x.val y.val) :
    ConnectedComponents.mk x = ConnectedComponents.mk y := by
  have he : ConnectedComponents.mk (display (false,false) x) =
      ConnectedComponents.mk (display (false,false) y) := mk_eq_of_joined h.joined_subtype
  have hs : s=1 ∨ s= -1 := by rw [←x.2.2.1];unfold sigma;split_ifs <;> simp
  rw [←(display_cont _).connectedComponentsMap_mk x,←(display_cont _).connectedComponentsMap_mk y] at he
  rcases hs with rfl|rfl
  · have hh := Capture.upper.expand_bijective.1 (a₁:=.inr (.inr (false,.inl (ConnectedComponents.mk x))))
      (a₂:=.inr (.inr (false,.inl (ConnectedComponents.mk y)))) he
    exact Sum.inl.inj (congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj hh)))
  have hh := Capture.upper.expand_bijective.1 (a₁:=.inr (.inr (false,.inr (ConnectedComponents.mk x))))
    (a₂:=.inr (.inr (false,.inr (ConnectedComponents.mk y)))) he
  exact Sum.inr.inj (congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj hh)))

theorem Charted.minus {x : Fields (-1)} {w : Data} {t : ℝ} (h : Charted x w t) : ¬ w.P < 0 := by
  have he : ¬w.q < 0 := by rw [←h.sign,x.2.2.1];norm_num
  unfold Data.P
  linarith only [le_of_not_gt he]

theorem three {x y : Fields (-1)} (hx : leadingTag x=0) (hy : leadingTag y=0) :
    ConnectedComponents.mk x=ConnectedComponents.mk y := by
  obtain ⟨w,t,h⟩ := charted x.2 hx
  obtain ⟨v,u,h'⟩ := charted y.2 hy
  exact same_component (h.join h' (iff_of_false h.minus h'.minus))

def subset (s : ℝ) : Set (CenteredComponents s unequalCounts) :=
  {c | ∃ x : Fields s, leadingTag x=0 ∧ ConnectedComponents.mk x=c}

theorem one_upper : Cardinal.mk (subset 1) ≤ 2 := by
  classical
  have h (c : subset 1) : ∃ (x : Fields 1) (w : Data) (t : ℝ),
      Charted x w t ∧ ConnectedComponents.mk x=c.val := by
    obtain ⟨x,hx,he⟩ := c.2
    obtain ⟨w,t,h⟩ := charted x.2 hx
    exact ⟨x,w,t,h,he⟩
  choose x w t hc he using h
  let key := fun a => decide ((w a).P < 0)
  have hinj : Injective key := by
    intro a b hab
    have ht : (w a).P < 0 ↔ (w b).P < 0 := by simpa [key] using hab
    exact Subtype.ext ((he a).symm.trans ((same_component ((hc a).join (hc b) ht)).trans (he b)))
  simpa using Cardinal.mk_le_of_injective hinj

theorem three_upper : Cardinal.mk (subset (-1)) ≤ 1 := by
  have h : Injective (fun _ : subset (-1) => ()) := by
    intro a b _
    obtain ⟨x,hx,he⟩ := a.2
    obtain ⟨y,hy,hf⟩ := b.2
    exact Subtype.ext (he.symm.trans ((three hx hy).trans hf))
  simpa using Cardinal.mk_le_of_injective h

end Chambers.Binest
