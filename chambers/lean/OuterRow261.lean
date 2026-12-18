import OuterSplit261
import SourceLower261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Hopf
open Chambers.Affine
variable {f : Coeff} {p : Plane} {s a : ℝ} {n : ℕ}

def Both (s : ℝ) (j k : ℕ∞) :=
  ∃ y z : sourceFields s unequalCounts, (signature y).2=(j,k) ∧ (signature z).2=(j,1)

theorem WithOuter.both (hc : WithOuter f p) (h : Steps a (n+1) (f,p))
    (hs : ∀ᶠ g in 𝓝 f, sigma g = s) : Both s (↑(n+2)) (↑(n+1)) := by
  obtain ⟨w,⟨_,hh,hp,q,hq⟩,hw⟩ :=
    ((hc.splitting h).and_eventually ((continuous_fst.tendsto (f,p)).eventually hs)).exists
  have ha := occupied_iff.mpr (show (sizes w.1 w.2).2 ≠ 0 by rw [hp]; simp)
  have hb := occupied_iff.mpr (show (sizes w.1 q).2 ≠ 0 by rw [hq]; simp)
  have hu : unequalCounts (sizes w.1 w.2) := by
    rw [hp]; change (↑(n+2):ℕ∞) ≠ ↑(n+1)
    exact_mod_cast (show n+2 ≠ n+1 by omega)
  have hv : unequalCounts (sizes w.1 q) := by
    rw [hq]; change (↑(n+2):ℕ∞) ≠ 1
    exact_mod_cast (show n+2 ≠ 1 by omega)
  obtain ⟨y,hy⟩ := source_signature hh ha hw hu
  obtain ⟨z,hz⟩ := source_signature hh hb hw hv
  exact ⟨y,z,by rw [hy,hp],by rw [hz,hq]⟩

theorem sigma_one (hd : delta f < 0) : ∀ᶠ g in 𝓝 f, sigma g = 1 := by
  filter_upwards [continuous_delta.continuousAt.eventually_lt_const hd] with g hg
  have ha : angularTag g = 1 := by
    change (if 0<delta g then 3 else 1) = 1
    rw [if_neg hg.not_gt]
  simp [sigma,ha]

theorem sigma_three (hd : 0 < delta f) : ∀ᶠ g in 𝓝 f, sigma g = -1 := by
  filter_upwards [continuous_delta.continuousAt.eventually_const_lt hd] with g hg
  have ha : angularTag g = 3 := by
    change (if 0<delta g then 3 else 1) = 3
    rw [if_pos hg]
  simp [sigma,ha]

end Chambers.Hopf
