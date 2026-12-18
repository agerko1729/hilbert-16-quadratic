import SecCeiling261

/-! At a strong upper nest of size three, the two damping roots
in the positive rectangular regime must have opposite signs. -/
open Set
noncomputable section
namespace Chambers.Ascend
open Chambers.Affine Tests
open Offset (Raw)
variable {p : Raw} {m : Plane}

theorem west_ceiling (hq : 0<p.q) (hk : p.q<1) (hb : p.B<0) (hg : 0<p.g)
    (hy : 0<m.2) (ht : tr p.make m≠0) : Ceiling (field p.make) m := by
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
  have hn : 0<(1+2*p.q)*p.g := by positivity
  obtain ⟨w⟩ := FourCycles.Perko.Chart.positive_pair L hl hb hn
  have hr : w.params.regular := ⟨(one_lt_div w.hr).mpr w.hrs,hq.ne',hk.ne,
    show p.q≠ -1 by linarith,w.P_ne⟩
  rw [←field_trace,spec] at ht
  have ht' : w.params.field.trace (w.change.map m)≠0 := by
    rw [w.trace];exact div_ne_zero ht (mul_ne_zero (neg_ne_zero.mpr w.B_ne) w.hr.ne')
  have hy' : 0<(w.change.map m).2 := by rw [w.ordinate];exact div_pos hy w.hr
  apply Ceiling.unscale w.change.nz
  apply Ceiling.unpush (Both.push w)
  rw [Both.mat,Perturb.field_coefficients]
  exact w.params.positive_count hr hq hk hy' ht'

theorem raw_positive (hq : 0<p.q) (hk : p.q<1) (hb : p.B≠0) (hg : p.g≠0)
    (hy : 0<m.2) (ht : tr p.make m≠0) (hn : 3≤(sizes p.make m).2) : 0<p.N := by
  have hP : 0<1+2*p.q := by positivity
  have hc : ¬Ceiling (field p.make) m := by
    intro he
    have hv : (3:ℕ∞)≤2 := hn.trans he
    norm_num at hv
  rcases lt_or_gt_of_ne hb with hb|hb <;> rcases lt_or_gt_of_ne hg with hg|hg
  · exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hb hP) hg
  · exact (hc (west_ceiling hq hk hb hg hy ht)).elim
  · exfalso
    apply hc
    have ht' : tr (right p).make (X m)≠0 := by rw [right_trace];exact neg_ne_zero.mpr ht
    have he := west_ceiling (p:=right p) (m:=X m) hq hk (neg_neg_of_pos hb) (neg_pos.mpr hg) hy ht'
    rw [←mx_formula] at he
    apply Ceiling.unscale (by norm_num : (-1:ℝ)≠0)
    simpa only [neg_one_smul] using Ceiling.unpush (map_right p) he
  exact mul_pos (mul_pos hb hP) hg

end Chambers.Ascend
