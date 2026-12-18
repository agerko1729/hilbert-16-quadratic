import AscendDrive261
import FourCycles.SourceStrip
import FourCycles.RegularNests
import FourCycles.RootMarks

/-! The profile bounds in the chart with just one direction at infinity
require only three distinct isolated orbits and a strong marked equilibrium. -/
open Set
noncomputable section
namespace Chambers.Ascend
open FourCycles FourCycles.Saddle
variable {p : Params} {m : Plane}

theorem profile (hp : p.saddleRange) (hc : 1+4*p.k*p.C < 0)
    (hm : 0<m.2) (ht : p.field.trace m ≠ 0)
    (hn : 3 ≤ (p.field.nest m).encard) :
    m∈p.field.good ∧ p.A<m.2 ∧ 0<p.field.trace m ∧ p.α<0 ∧
      ∃ b : Positive.Profile, Positive.Represents p b ∧ 0<b.d ∧ One.SourceDomain p b := by
  have hn' : ¬(p.field.nest m).Subsingleton := by
    intro h
    have h₃ := hn.trans (encard_le_one_iff_subsingleton.mpr h)
    norm_num at h₃
  have hv : m∈p.field.marks := by
    change (p.field.nest m).Nonempty
    by_contra! h
    exact hn' (h ▸ subsingleton_empty)
  have hg := (disk_marks p.field).subset_good hv
  obtain ⟨b,h,_,hd'⟩ := One.opposite_domain hp hc (regular_nest hp hm) hn'
  rcases Params.sign_of_upper_mark hp hm hv with ⟨_,ha⟩|⟨e,_⟩|⟨htr,hα⟩
  · have hs := mul_pos (show 0 < 1+p.A by linarith only [hp.1]) ha
    rw [h.shift_eq] at hs
    have hd : b.d<0 := neg_of_mul_pos_right
      (pos_of_mul_pos_left hs (add_pos hp.1 b.S_pos).le) (neg_nonpos.mpr b.u_pos.le)
    exact (ChamberInputs.DriveTest.sink_count h hd hm hn).elim
  · exact (ht e).elim
  have hA : p.A<m.2 := by
    rw [Params.mark_trace hp hm hg.1,Params.h,div_pos_iff_of_pos_right hm] at htr
    exact sub_pos.mp (pos_of_mul_pos_left htr (by linarith only [hm]))
  have hd : 0 < b.d := by
    have hs := mul_neg_of_pos_of_neg (show 0 < 1+p.A by linarith only [hp.1]) hα
    rw [h.shift_eq] at hs
    exact pos_of_mul_neg_right (neg_of_mul_neg_left hs (add_pos hp.1 b.S_pos).le)
      (neg_nonpos.mpr b.u_pos.le)
  exact ⟨hg,hA,htr,hα,b,h,hd,hd' hd⟩

end Chambers.Ascend
