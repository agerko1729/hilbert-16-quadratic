import TieUnequal261
import Paint261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Tie
open Chambers.Affine Chambers.Signs
variable {x : Spot} {u v w q : Plane} {f : Coeff} {m : Plane}

structure Frame (x : Spot) (u v w : Plane) : Prop where
  first : shade x u nm
  next : shade x v np
  last : shade x w np
  direct : spins u v w < 0

theorem Frame.list (h : Frame x u v w) : lists x.1 ![u,v,w] := by
  constructor
  · intro i; fin_cases i
    · exact h.first.1
    · exact h.next.1
    exact h.last.1
  have hh := h.direct.ne
  simp only [spins,mul_ne_zero_iff] at hh
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [hh.1.1,hh.1.2,hh.2,wedge_rev v u,wedge_rev w v,wedge_rev u w]

theorem Frame.all (h : Frame x u v w) (hi : ¬badInfinity x.1) (ht : angularTag x.1=3) :
    full x (triple nm np np) := trio hi ht h.first h.next h.last h.direct

def line (u v : Plane) := ∃ a : ℝ, a ≠ 0 ∧ v = a • u

theorem Frame.covers (h : Frame x u v w) (hi : ¬badInfinity x.1) (ht : angularTag x.1=3)
    (hq : root x.1 q) : line u q ∨ line v q ∨ line w q := by
  have hh : (dirs x.1).encard = ENat.card (Fin 3) := by
    rw [count_dirs ((infinity_regular_iff _).mp hi).2,ht]
    simp
  obtain ⟨i,t,he,hs⟩ := Signs.covers h.list hh hq
  fin_cases i
  · exact .inl ⟨_,he,hs⟩
  · exact .inr (.inl ⟨_,he,hs⟩)
  exact .inr (.inr ⟨_,he,hs⟩)

theorem line.same (h : line u v) : tint x v = tint x u := by
  obtain ⟨a,ha,rfl⟩ := h
  exact tint_scale ha

theorem Frame.choose (h : Frame x u v w) (hi : ¬badInfinity x.1) (ht : angularTag x.1=3)
    {a : Color} (hq : shade x q a) : (a=nm ∧ line u q) ∨ (a=np ∧ (line v q ∨ line w q)) := by
  rcases h.covers hi ht hq.1 with hu|hv|hw
  · exact .inl ⟨hq.2.2.symm.trans (hu.same.trans h.first.2.2),hu⟩
  · exact .inr ⟨hq.2.2.symm.trans (hv.same.trans h.next.2.2),.inl hv⟩
  exact .inr ⟨hq.2.2.symm.trans (hw.same.trans h.last.2.2),.inr hw⟩

theorem line.rat (h : line u v) : ratio f v = ratio f u := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ratio_scale ha

theorem orient {a b c : Plane} (hu : line u a) (hv : line v b) (hw : line w c)
    (he : spins a b c < 0) : spins u v w < 0 := by
  obtain ⟨s,hs,rfl⟩ := hu
  obtain ⟨t,ht,rfl⟩ := hv
  obtain ⟨r,hr,rfl⟩ := hw
  exact (spins_scale hs ht hr).mp he

theorem Frame.unique (h : Frame x u v w) (hi : ¬badInfinity x.1) (ht : angularTag x.1=3)
    {a b c : Plane} (he : Frame x a b c) : line v b ∧ line w c := by
  have ha := h.choose hi ht he.first
  have hb := h.choose hi ht he.next
  have hc := h.choose hi ht he.last
  simp [nm,np] at ha hb hc
  rcases hb with hb|hb <;> rcases hc with hc|hc
  · have hu := orient ha hb hc he.direct
    simp [spin2] at hu
  · exact ⟨hb,hc⟩
  · have hu := orient ha hb hc he.direct
    have hd : spins u w v = -spins u v w := by unfold spins wedge; ring
    rw [hd] at hu
    linarith [h.direct]
  have hu := orient ha hb hc he.direct
  simp [spin2] at hu

def higher (x : Spot) (a : Bool) := ∃ u v w, Frame x u v w ∧
  (if a then ratio x.1 w < ratio x.1 v else ratio x.1 v < ratio x.1 w)

theorem incompatible (hi : ¬badInfinity x.1) (ht : angularTag x.1=3) (he : higher x false) :
    ¬higher x true := by
  obtain ⟨u,v,w,h,hl⟩ := he
  rintro ⟨a,b,c,h',hr⟩
  obtain ⟨hb,hc⟩ := h.unique hi ht h'
  change ratio x.1 c < ratio x.1 b at hr
  rw [hb.rat,hc.rat] at hr
  exact hr.not_gt hl

end Chambers.Tie
