/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import FourCycles.LargeShift
import FourCycles.RegularNests

/-!
One specified nonattracting orbit in the positive-degree saddle chart.
The comparisons are from agerko1729/hilbert-16-quadratic, revision
6d37592575d94f88fe62dfdfc4c5bff25506a7fd. The proof uses the
duration versions of the tests underlying One.source_domain.
It also treats small indices without an angular discriminant assumption.
-/

namespace ChamberInputs
open Set FourCycles FourCycles.Saddle FourCycles.One
noncomputable section

variable {p : Params} {b : Positive.Profile} {Γ : Orbit} {P : ℝ → ℝ} {r : ℝ}

private theorem not_short (hp : p.saddleRange) (hΓ : Γ ⊆ upperHalfPlane)
    (hP : ReturnAt p.field Γ P r) (hn : 1 ≤ deriv P r) :
    ∃ z : Saddle.Flights p, z.i.duration ≤ z.e.duration := by
  obtain ⟨L,_,u,he⟩ := flights_of_return hp hΓ hP
  rw [he, ← Real.exp_zero, Real.exp_le_exp, sub_nonneg] at hn
  exact ⟨u.paired hp,hn⟩

private theorem cutoff_of_orbit (h : Positive.Represents p b) (z : Saddle.Flights p)
    (hz : z.i.duration ≤ z.e.duration) : b.cutoff^2 < b.S := by
  by_contra! hh
  let v := Positive.Flights.of_saddle z
  exact hz.not_gt ((v.wings h).smooth_duration v.common (b.smooth_inc hh))

/-- In the one-direction chart a single nonattracting orbit forces
two opposite corrected roots, even at a neutral orbit. -/
theorem positive_one_profile (hp : p.saddleRange) (hq : 0 < p.q) (hk : 0 < p.k)
    (hc : 1+4*p.k*p.C < 0) (hΓ : Γ ⊆ upperHalfPlane)
    (hP : ReturnAt p.field Γ P r) (hn : 1 ≤ deriv P r) :
    ∃ b : Positive.Profile, Positive.Represents p b ∧ b.cutoff^2 < b.S := by
  obtain ⟨z,hz⟩ := not_short hp hΓ hP hn
  have hb : Positive.correction p 0 < 0 := by
    rw [correction_zero,sub_neg]
    exact lt_of_not_ge (fun h => hz.not_gt (corrected_duration hp hq hk hc h z))
  obtain ⟨hs,hs'⟩ := scale_bounds hp hk hc
  obtain ⟨b,h⟩ := represented hp.1 hq hk (by linarith) hb
  exact ⟨b,h,cutoff_of_orbit h z hz⟩

private theorem low_far (hp : p.saddleRange) (h : Positive.Represents p b)
    (hd : 0 < b.d) (hlow : p.q ≤ 1/3) (hA : p.A ≤ index p)
    (hfar : index p ≤ b.ρ) (z : Saddle.Flights p) : z.e.duration < z.i.duration := by
  have hq := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  have hu := work_low hp h hd hlow hA
  obtain ⟨c,hc,⟨cut⟩,he,after⟩ := work_cut h hp hd hu z
  let w := (Positive.Flights.of_saddle z).wings h
  have hi : c ∈ Ioc 0 z.i.h := ⟨hc.1,hc.2.le.trans (min_le_left _ _)⟩
  have ho : c ∈ Ioc 0 z.e.h := ⟨hc.1,hc.2.le.trans (min_le_right _ _)⟩
  have pos : W p (z.l c) < W p (z.n c) := by
    apply hu _ _ (z.left c hi).1 (z.left c hi).2.1 (z.right c ho).1
      ((z.left c hi).2.2.trans (z.right c ho).2.symm)
    obtain ⟨ha,hb⟩ := net_at hp z ⟨hc.1,hc.2.le⟩
    change work p b (right p c)-work p b (left p c) = 0 at he
    rw [ha,hb] at he
    linarith only [he]
  have hf : F p (z.n c) < 0 :=
    F_after hp hq hk (hfar.trans_lt (w.beyond_root ⟨hc.1,hc.2.le⟩ hd pos.le))
  let d := fun x => W p (z.l x) - p.γ*(x-c)
  have formula (x : ℝ) (hx : x ∈ Ioc 0 z.i.h) :
      d x = b.u*wing p b.ρ b.S (z.l x) - p.γ*F p (z.n c) := by
    obtain ⟨hx₀,hxA,hxx⟩ := z.left x hx
    have hcc := (z.right c ho).2
    rw [height_eq p (by linarith)] at hxx hcc
    have gap : x-c = F p (z.n c) - F p (z.l x) := by linarith only [hxx,hcc]
    unfold d
    rw [force_wing h hx₀ hxA.ne,gap]
    ring
  apply cut.duration z.common.symm hc.1 (fun x hx => (after x hx).le)
  intro k hk' x hx hy
  let y := Excursion.stretch c k x
  have hxy : x < y := by unfold y Excursion.stretch; nlinarith [hx.1]
  have hx' : x ∈ Ioc 0 z.i.h := ⟨hc.1.trans hx.1,(hxy.trans hy).le⟩
  have hy' : y ∈ Ioc 0 z.i.h := ⟨hx'.1.trans hxy,hy.le⟩
  obtain ⟨xpos,xA,_⟩ := z.left x hx'
  have hdpos : 0 < d x := by
    have hpγ : 0 < p.γ := by rw [←Positive.gamma_eq];exact (Positive.gamma_bounds hq).1
    rw [formula x hx',wing_eq h]
    have hQ := zero_lt_one.trans (b.Q_left_gt (h.A.symm ▸ xA) hd)
    exact sub_pos.mpr ((mul_neg_of_pos_of_neg hpγ hf).trans
      (mul_pos b.u_pos (mul_pos (mul_pos (J_pos p xpos) (add_pos xpos b.S_pos)) hQ)))
  have dec : d y < d x := by
    rw [formula y hy',formula x hx']
    apply sub_lt_sub_right
    exact mul_lt_mul_of_pos_left (wing_left h hd hA (z.left y hy').1
      (w.l_dec hx'.1 hxy hy'.2) xA) b.u_pos
  have hh : d y < k*d x := dec.trans (lt_mul_of_one_lt_left hdpos hk')
  have hyx : y-c=k*(x-c) := by unfold y Excursion.stretch;ring
  unfold d at hh
  rw [hyx] at hh
  change W p (z.l y)/k < W p (z.n x)
  refine lt_trans ?_ (after x ⟨hx.1,lt_min (hxy.trans hy) hx.2⟩)
  rw [div_lt_iff₀ (by linarith only [hk'])]
  linarith only [hh]

private theorem high_domain (hp : p.saddleRange) (h : Positive.Represents p b)
    (hd : 0 < b.d) (hq : 1/3 < p.q) (hs : b.cutoff^2 < b.S) (hc : ¬b.criterion)
    (z : Saddle.Flights p) (hz : z.i.duration ≤ z.e.duration) : SourceDomain p b := by
  have hq' := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  have hi : 0 < index p := div_pos hk hq'
  have hS : 1 < b.S := by rw [cutoff_eq h] at hs;nlinarith only [hi,hs]
  have ha : p.A < largeRadius p := by
    by_contra! hle
    exact hz.not_gt (high_duration_bound hp h hd hS hq ((index_le_large hk hq).trans hle)
      (.inl ((threshold_eq hp hq' hk).mpr hle)) z)
  have prod (hm : index p < p.A) : b.ρ*b.S/p.A < 1+1/level p := by
    by_contra! ht
    have hL : 0 < level p := by
      have hA := hp.1
      rw [level_eq hp hq' hk]
      positivity
    have he : 1 ≤ (b.ρ*b.S/p.A-1)*level p :=
      (div_le_iff₀ hL).mp (by linarith only [ht])
    have hb : b.u ≤ scaleRatio p*level p := by
      rw [scaleRatio_eq h,mul_assoc]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left he b.u_pos.le
    exact hz.not_gt (high_duration_bound hp h hd hS hq hm.le (.inr hb) z)
  refine ⟨hq,ha,hs,hc,?_,?_,prod⟩
  · intro hm
    by_contra! hf
    exact hz.not_gt (high_shift_duration h hp hd hq hs.le (.inl ⟨hm,hf⟩) z)
  intro hm
  by_contra! hf
  have hu := narrow_of_large hp h hq hm ha hs.le hf (prod hm)
  exact hz.not_gt (high_shift_duration h hp hd hq hs.le (.inr ⟨hm.le,hf,hu⟩) z)

/-- A single nonattracting source orbit in the one-direction or
larger-saddle chart. The low-index alternative requires three
distinct directions when the angular roots are simple. -/
theorem positive_source_domain (hp : p.saddleRange) (h : Positive.Represents p b)
    (hd : 0 < b.d) (hΓ : Γ ⊆ upperHalfPlane) (hP : ReturnAt p.field Γ P r)
    (hn : 1 ≤ deriv P r) :
    b.cutoff^2 < b.S ∧ ¬b.criterion ∧ (SourceDomain p b ∨
      (p.q ≤ 1/3 ∧ 0 ≤ 1+4*p.k*p.C ∧ p.A < p.k/(1+p.q) ∧ b.ρ < index p)) := by
  obtain ⟨z,hz⟩ := not_short hp hΓ hP hn
  have hs := cutoff_of_orbit h z hz
  have hn' : ¬b.criterion := by
    intro hc
    have hh := (Positive.Flights.of_saddle z).attracts_of_criterion h hd hc
    rw [←Real.exp_zero, Real.exp_lt_exp, sub_neg] at hh
    exact hz.not_gt hh
  refine ⟨hs,hn',?_⟩
  rcases lt_or_ge (1/3:ℝ) p.q with hhigh|hlow
  · exact .inl (high_domain hp h hd hhigh hs hn' z hz)
  have hq := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  have hm : 2 ≤ index p := by rw [index,le_div_iff₀ hq,Params.k];linarith only [hlow]
  have hS : 25 ≤ b.S := by rw [cutoff_eq h] at hs;nlinarith only [hs,hm]
  have ha : p.A ≤ index p := by
    by_contra! hh
    have hF := initial_nonpos hp hq hk
      ((div_le_div_of_nonneg_left hk.le hq (by linarith)).trans hh.le)
    exact hz.not_gt (gap_duration hp h hd
      (low_increasing hp h hd (by linarith only [hS]) hlow (hm.trans hh.le)) hF z)
  refine .inr ⟨hlow,?_,?_,?_⟩
  · by_contra! hh
    exact hz.not_gt (shift_duration h hp hd hlow ha hS (gamma_bound h hp hh) z)
  · by_contra! hh
    exact hz.not_gt (work_duration h hp (initial_nonpos hp hq hk hh) hd
      (work_low hp h hd hlow ha) z)
  by_contra! hh
  exact hz.not_gt (low_far hp h hd hlow ha hh z)

end
end ChamberInputs
