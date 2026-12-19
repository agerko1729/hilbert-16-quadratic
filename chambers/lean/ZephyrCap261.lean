/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Coercivity on the weak branches: one orbit suffices. -/
import AscendWeakBound261
import ZephyrBrookStone261
open Set FourCycles FourCycles.Saddle
noncomputable section
namespace ChamberWeakBound
open Chambers.Bautin.Sky (Mismatch)

variable {p:Params} {B:ℝ}
theorem pair_of_match (hp : p.saddleRange) (hq : -1 < p.q) (hz : p.α=0)
    (hm:¬Mismatch p) : ∃l n, Match p l n:=by
  unfold Mismatch at hm;push Not at hm
  obtain ⟨l,n,hl,hlA,hAn,he,hw⟩:=hm
  rw [height_eq p hq.ne'] at he
  have hf : F p l=F p n := by linarith only [he]
  refine ⟨l,n,hl,hlA,hAn,hf,?_⟩
  have hk : p.k ≠ 0 := hp.2.1
  have hb : 1+p.q ≠ 0 := by linarith only [hq]
  rw [force_regular p hp.1 hk hp.2.2.1 hb hp.2.2.2 hl hlA.ne,
    force_regular p hp.1 hk hp.2.2.1 hb hp.2.2.2 (hp.1.trans hAn) hAn.ne',
    hz,hf] at hw
  linarith only [hw]

theorem ceiling_of_match (hA : 0 < p.A) (hq : 0 < p.q) (hk : p.q<1)
    (ht : 0 < p.θ) (hb : 0 < p.β) (hz : p.α=0)
    (hm:¬Mismatch p) (hs : p.β ≤ B*p.A) :
    p.A < ceiling p B := by
  by_cases ha : p.A < max 1 (2*(p.k/p.q))
  · exact ha.trans_le (le_max_left _ _)
  have hk' : 0 < p.k := sub_pos.mpr hk
  obtain ⟨l,n,h⟩ := pair_of_match (p.saddleRange_of_positive hA hq hk) (by linarith only [hq]) hz hm
  obtain ⟨hj,ht'⟩ := h.bits hk' ht hb
  have hu := h.growth hq hk' ((le_max_left _ _).trans (le_of_not_gt ha))
    (h.before hq hj) ((le_max_right _ _).trans (le_of_not_gt ha))
  have hB := pos_of_mul_pos_left (hb.trans_le hs) hA.le
  have hG : 0 < gain p := by unfold gain;positivity
  have he : n < (B/p.θ)*p.A := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ ht];linarith only [ht',hs,ht]
  have ht'' := Real.rpow_lt_rpow h.pos.le he hk'
  rw [Real.mul_rpow (by positivity) hA.le] at ht''
  have hh : p.A^p.q*p.A^p.k=p.A := by
    rw [←Real.rpow_add hA,show p.q+p.k=1 by unfold Params.k;ring, Real.rpow_one]
  have hi : p.A^p.q*gain p < (B/p.θ)^p.k := by
    apply lt_of_mul_lt_mul_right _ (Real.rpow_nonneg hA.le p.k)
    calc
      _ = p.A*gain p := by rw [mul_right_comm,hh]
      _ < _ := hu.trans ht''
  refine lt_of_lt_of_le ?_ (le_max_right _ _)
  exact (Real.lt_rpow_inv_iff_of_pos hA.le (by positivity) hq).mpr ((lt_div_iff₀ hG).mpr hi)


end ChamberWeakBound
