/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import AscendLargerFlow261
import AscendSourceRatio261

noncomputable section
namespace ChamberInputs
open Set FourCycles FourCycles.Oblique
variable {p : Params} {m : Plane} {G : Orbit} {P : ℝ → ℝ} {r : ℝ}

/-- The cubic sign at every physical contact of an upper strong source
in the larger chart. -/
theorem larger_contact (hA : 0 < p.A) (hq : 0 < p.q) (hk : 0 < p.k)
    (hd : 0 < disc p) (ht : p.θ < 0) (hy : 0 < m.2) (hs : 0 < p.field.trace m)
    (hG : G ∈ p.field.nest m) (hr : ReturnAt p.field G P r) (h : Contact P r) :
    iteratedDeriv 3 (P-id) r < 0 := by
  have hp := p.saddleRange_of_positive hA hq (sub_pos.mp hk)
  have hm : m ∈ p.field.marks := ⟨G,hG⟩
  have ha : p.α < 0 := by
    rcases Params.sign_of_upper_mark hp hy hm with ⟨he,_⟩|⟨he,_⟩|⟨_,ha⟩
    · exact (hs.not_gt he).elim
    · exact (hs.ne' he).elim
    exact ha
  rcases lt_or_ge p.β 0 with hb|hb
  · obtain ⟨d,_,hB,hQ,hQ'⟩ := larger_direction hA hq hk hd ht
    exact larger_source_both_sign d hB hQ hQ' ha hb hy hs hG hr h
  obtain ⟨b,hb⟩ := larger_represents hA hq hk ht hb ((Saddle.regular_nest hp hy).matched hm)
  have hd' : 0 < b.d := by
    have hv := mul_neg_of_pos_of_neg (show 0 < 1+p.A by linarith) ha
    rw [hb.shift_eq] at hv
    exact pos_of_mul_neg_right (neg_of_mul_neg_left hv (add_pos hA b.S_pos).le) (neg_neg_of_pos b.u_pos).le
  exact larger_source_sign hb hd' hd hy hs hG hr h

end ChamberInputs

namespace Chambers.Ascend
open Set FourCycles Saddle Restoration Confinement One.Stable
variable {p : Params} {m : Plane} {x L R : ℝ}

theorem larger_cubic (hp : LargerSide p) (ht : 0<p.field.trace m) (hm : m∈p.field.good) (hy : 0<m.2)
    (hh : HasRay p.field m x) (h : Triple (Confinement.delta p.field m) L R x) :
    iteratedDeriv 3 (Confinement.delta p.field m) x<0 := by
  obtain ⟨G,hg,hr⟩ := hh.orbit hm.1 (sub_eq_zero.mp h.1.1.2)
  have he : launch m x∈G∩markRay m := hg.symm ▸ mem_singleton _
  have hv := periodic_inside hr.periodic hm (horiz p) he.1
  have hu := strong_orbit hr.periodic hm.1 (horiz p) ht.ne' hv
  have h₁ := (contact_iff_displacement (hh.regular hm.1).1.contDiffAt).mpr ⟨h.1.1.2,h.1.2,h.2⟩
  exact ChamberInputs.larger_contact hp.pos hp.left (sub_pos.mpr hp.right) hp.contrast hp.theta hy ht hu hr h₁

theorem larger_bound (hp : LargerSide p) (hb : 0≤p.β) (ht : 0<p.field.trace m) (hα : p.α<0)
    (hm : m∈p.field.good) (hy : 0<m.2) (hh : ∀ r∈Icc L R, HasRay p.field m r)
    (hl : 0<Confinement.delta p.field m L) (hu : Confinement.delta p.field m R≠0) :
    ¬FourCountingMultiplicity (Confinement.delta p.field m) L R :=
  bounded hp.pos hp.left hp.right hα (.inr ⟨hp.theta,hb⟩) hm hy hh hl hu
    (fun _ h => larger_cubic hp ht hm hy (hh _ (Ioo_subset_Icc_self h.1.1.1)) h)

theorem Stack.larger_slopes (t : Stack p m) (h : LargerSide p) (hb : 0≤p.β) :
    deriv (Confinement.delta p.field m) t.l<0 ∧ 0<deriv (Confinement.delta p.field m) t.c ∧ deriv (Confinement.delta p.field m) t.r<0 := by
  obtain ⟨ht,hα⟩ := t.larger_source h
  obtain ⟨L,R,hL,hl,hr,hleft,hright,hret⟩ := window t.high ht t.low.ray.pos (t.lc.trans t.cr).le
  have hu : ∀ x∈Icc L R, HasRay p.field m x := fun x hx => hret x ⟨hL.trans_le hx.1,hx.2⟩
  have hc := larger_bound h hb ht hα t.good t.low.pos hu hleft hright
  have a : ZeroAt (Confinement.delta p.field m) L R t.l := ⟨⟨hl,t.lc.trans (t.cr.trans hr)⟩,sub_eq_zero.mpr t.low.fix⟩
  have b : ZeroAt (Confinement.delta p.field m) L R t.c := ⟨⟨hl.trans t.lc,t.cr.trans hr⟩,sub_eq_zero.mpr t.mid.fix⟩
  have c : ZeroAt (Confinement.delta p.field m) L R t.r := ⟨⟨b.1.1.trans t.cr,hr⟩,sub_eq_zero.mpr t.high.fix⟩
  have he : ¬(deriv (Confinement.delta p.field m) t.l=0 ∨ deriv (Confinement.delta p.field m) t.c=0 ∨ deriv (Confinement.delta p.field m) t.r=0) :=
    fun hh => hc (.inr (.inl ⟨t.l,t.c,t.r,t.lc,t.cr,a,b,c,hh⟩))
  push Not at he
  exact t.source_slopes ht he

end Chambers.Ascend
