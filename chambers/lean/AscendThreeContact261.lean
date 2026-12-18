/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import FourCycles.DefiniteMiddle
import FourCycles.OrderedFour
import AscendTransfer261
import PositiveTests261
import AscendContacts261

/-!
A physical contact in the larger saddle chart, with opposite
corrected roots. The source case of DefiniteMiddle.lean in
agerko1729/hilbert-16-quadratic starts with four distinct
orbits. Here the neutral one itself supplies the probe, the
positive ordinate of the mark, and the reversed return.
-/
namespace ChamberInputs

open FourCycles FourCycles.Oblique Set
noncomputable section
variable {p : Params} {m : Plane} {G : Orbit} {P : ℝ → ℝ} {r : ℝ}

private theorem poles (c : Perko.Chart) (hc : c.B < 0) (hg : (1+2*c.q)*c.g < 0) :
    Nonempty c.Roots := by
  let D := c.d^2+4*c.B*((1+2*c.q)*c.g)
  have hd : c.d^2 < D := by unfold D; nlinarith only [mul_pos_of_neg_of_neg hc hg]
  have hw : (Real.sqrt D)^2 = D := Real.sq_sqrt ((sq_nonneg _).trans hd.le)
  have hy := Real.sqrt_nonneg D
  have hp : c.d < Real.sqrt D := by nlinarith only [hd,hw,hy]
  have hn : -c.d < Real.sqrt D := by nlinarith only [hd,hw,hy]
  have hb : 0 < -2*c.B := by linarith
  have hb' := hc.ne
  refine ⟨⟨(Real.sqrt D+c.d)/(-2*c.B),(Real.sqrt D-c.d)/(-2*c.B),
    div_pos (by linarith) hb,div_pos (by linarith) hb,hb',?_,?_⟩⟩
  · field_simp; ring
  · field_simp
    unfold D at *
    nlinarith only [hw]

theorem direction_positive (d : Definite.Direction p)
    (hm : m ∈ p.field.good) (hy : 0 < m.2) (ht : 0 < p.field.trace m) :
    0 < d.poly (d.change.map m).2 := by
  let y := (d.change.map m).2
  have hpos : 0 < y := d.upper hm hy
  have hu : 0 < d.poly y := by
    have hv : (chart p d.r m).2 = y := by unfold y Definite.Direction.change; rw [raw_apply]
    have hz : d.poly y = dampingNumerator p d.r m := by
      rw [←hv]
      exact (damping_eq _ _ d.root d.det.ne' m).symm
    rw [hz,dampingNumerator,hm.1,hv]
    simpa only [lin,Prod.snd_zero,Prod.fst_zero,mul_zero,sub_self,sub_zero] using mul_pos hpos ht
  exact hu

theorem pole_probe (d : Definite.Direction p) (hB : d.v.B < 0)
    (hm : m ∈ p.field.good) (hy : 0 < m.2) (ht : 0 < p.field.trace m)
    (hx : ∃ x < 0, 0 < d.poly x) : Nonempty d.v.Roots := by
  obtain ⟨x,hx,hf⟩ := hx
  let y := (d.change.map m).2
  have hpos : 0 < y := d.upper hm hy
  have hu : 0 < d.poly y := direction_positive d hm hy ht
  apply poles d.v hB
  change d.P*d.v.g < 0
  by_contra! hab
  have hz : 0 ≤ (y-x)*(d.P*d.v.g+d.v.B*x*y) :=
    mul_nonneg (sub_nonneg.mpr (hx.trans hpos).le)
      (add_nonneg hab (mul_pos (mul_pos_of_neg_of_neg hB hx) hpos).le)
  have h₁ := mul_pos hpos hf
  have h₂ := mul_neg_of_neg_of_pos hx hu
  unfold Definite.Direction.poly at h₁ h₂
  linarith only [hz,h₁,h₂]

theorem reflected_contact (d : Definite.Direction p) (hB : d.v.B < 0)
    (w : d.v.Roots) (hy : 0 < m.2) (ht : 0 < p.field.trace m)
    (hG : G ∈ p.field.nest m) (hr : ReturnAt p.field G P r) (h : Contact P r) :
    ∃ Q : ℝ → ℝ, w.params.contactAt Q r ∧
      iteratedDeriv 3 (Q-id) r = -iteratedDeriv 3 (P-id) r := by
  have hm := (disk_marks p.field).subset_good (show m ∈ p.field.marks from ⟨G,hG⟩)
  have hop := d.change.nest hG
  let a := w.change.map (d.change.map m)
  have hw := w.change.nest hop
  have hgood := (disk_marks w.params.field).subset_good
    (show a ∈ w.params.field.marks from ⟨_,hw⟩)
  have hya : 0 < a.2 := by
    rw [show a.2 = (d.change.map m).2 / w.s from w.ordinate _]
    exact div_pos (d.upper hm hy) w.hs
  have hta : w.params.field.trace a < 0 := by
    unfold a
    rw [w.trace,d.trace]
    exact div_neg_of_pos_of_neg ht (mul_neg_of_neg_of_pos hB w.hs)
  obtain ⟨S,hS,hs⟩ := d.change.returnAt hr ((matrix p d.r).linear.contDiff.add contDiff_const)
  have hp : 0 < d.change.scale := zero_lt_one
  have heq : S = P := hs.elim (fun hh => hh.2) (fun hh => (hp.not_gt hh.1).elim)
  subst S
  have hs' : w.change.scale < 0 := inv_neg''.mpr (mul_neg_of_neg_of_pos hB w.hs)
  obtain ⟨Q,hQ,hC,hneg⟩ := reverse_cubic w.change hS hs'
    (w.matrix.linear.contDiff.add contDiff_const) h
  exact ⟨Q, ⟨a,_,hya,⟨hgood,hta⟩,Confinement.upper_orbit hQ.periodic hw.2.2 hw.2.1 hya,
    hw.2.2,hQ,hC⟩,hneg⟩

/-- One specified physical orbit in the larger source chart. -/
theorem larger_source_sign {b : Positive.Profile}
    (h : Positive.Represents p b) (hs : 0 < b.d) (hc : 0 < 1+4*p.k*p.C)
    (hy : 0 < m.2) (ht : 0 < p.field.trace m)
    (hG : G ∈ p.field.nest m) (hr : ReturnAt p.field G P r) (hP : Contact P r) :
    iteratedDeriv 3 (P-id) r < 0 := by
  obtain ⟨d,hq,hB⟩ := Definite.node_direction h hc
  have hp := p.saddleRange_of_positive d.A d.q (sub_pos.mp d.k)
  have hm := (disk_marks p.field).subset_good (show m ∈ p.field.marks from ⟨G,hG⟩)
  have hu := Confinement.upper_orbit hr.periodic hG.2.2 hG.2.1 hy
  have hnc := (positive_source_domain hp h hs hu hr hP.tangent.ge).2.1
  obtain ⟨w⟩ := pole_probe d hB hm hy ht (d.negative_probe h hq hB hs hnc)
  have hC : w.params.C < 0 := by
    change d.v.C / d.v.B^2 < 0
    apply div_neg_of_neg_of_pos _ (sq_pos_of_neg hB)
    change p.q*(p.q*d.v.q-1) < 0
    apply mul_neg_of_pos_of_neg d.q
    linarith only [d.B_eq,hB,sub_pos.mp d.k]
  obtain ⟨Q,hQ,he⟩ := reflected_contact d hB w hy ht hG hr hP
  have hh := reflected_middle (d.opposite_reg w hq.ne') hq hC hQ
  rw [he,neg_pos] at hh
  exact hh

end
end ChamberInputs
