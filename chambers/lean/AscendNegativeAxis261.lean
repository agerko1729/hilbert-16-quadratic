import AscendMatch261
import AscendNegative261

/-! At a strong upper nest of size three, the two damping roots
in the strict least-index regime must have opposite signs. -/
open Set
noncomputable section
namespace Chambers.Ascend
open Chambers.Affine Tests
open Offset (Raw)
variable {p : Raw} {m : Plane}

theorem least_ceiling (hq : -(1/2)<p.q) (hk : p.q<0) (hs' : 0<(chart p).score) (hb : p.B<0) (hg : 0<p.g)
    (hy : 0<m.2) : Ceiling (field p.make) m := by
  by_cases hh : ((field p.make).nest m).Nonempty
  swap;exact (show Narrow _ _ from fun _ h _ _ => (hh ⟨_,h⟩).elim).ceiling
  obtain ⟨G,hG₀⟩ := hh
  have hG := hG₀.1.1
  have hs := hG₀.2.2
  rw [spec] at hG
  obtain ⟨z,hz,hz',⟨T,hT,hper⟩,e⟩ := hG
  let L : FourCycles.Loop (chart p).field := ⟨z,hz,hz',T,hT,hper⟩
  have hl : ∀ t, 0 < (L.z t).2 := by
    rcases FourCycles.Perko.Chart.half_plane L with hl|hl
    · exact hl
    obtain ⟨s,hs⟩ := (FourCycles.Perko.Chart.frame.surrounds_level
      (show FourCycles.Surrounds (range L.z) m from e.symm ▸ hs)).2
    simp only [FourCycles.Perko.Chart.height] at hs
    exact ((hl s).not_gt (hy.trans hs)).elim
  have hn : 0<(1+2*p.q)*p.g := mul_pos (by linarith) hg
  obtain ⟨w⟩ := FourCycles.Perko.Chart.positive_pair L hl hb hn
  have hr : w.params.regular := ⟨(one_lt_div w.hr).mpr w.hrs,hk.ne,(hk.trans zero_lt_one).ne,
    show p.q≠ -1 by linarith,w.P_ne⟩
  have hy' : 0<(w.change.map m).2 := by rw [w.ordinate];exact div_pos hy w.hr
  apply Ceiling.unscale w.change.nz
  apply Ceiling.unpush (Both.push w)
  rw [Both.mat,Perturb.field_coefficients]
  have hu : 0<w.params.L := by
    rw [←w.L_score] at hs'
    exact pos_of_mul_pos_left hs' (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  exact w.params.small_positive_count hr hq hk hu hy'

theorem raw_least (hq : -(1/2)<p.q) (hk : p.q<0) (hs' : 0<(chart p).score) (hb : p.B≠0) (hg : p.g≠0)
    (hy : 0<m.2) (hn : 3≤(sizes p.make m).2) : 0<p.N := by
  have hP : 0<1+2*p.q := by linarith
  have hc : ¬Ceiling (field p.make) m := by
    intro he
    have hv : (3:ℕ∞)≤2 := hn.trans he
    norm_num at hv
  rcases lt_or_gt_of_ne hb with hb|hb <;> rcases lt_or_gt_of_ne hg with hg|hg
  · exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hb hP) hg
  · exact (hc (least_ceiling hq hk hs' hb hg hy)).elim
  · exfalso
    apply hc
    have hv : 0<(chart (right p)).score := by simpa [right,chart,FourCycles.Perko.Chart.score] using hs'
    have he := least_ceiling (p:=right p) (m:=X m) hq hk hv (neg_neg_of_pos hb) (neg_pos.mpr hg) hy
    rw [←mx_formula] at he
    apply Ceiling.unscale (by norm_num : (-1:ℝ)≠0)
    simpa only [neg_one_smul] using Ceiling.unpush (map_right p) he
  exact mul_pos (mul_pos hb hP) hg

end Chambers.Ascend
