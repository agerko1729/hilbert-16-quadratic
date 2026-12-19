import SkiesCoastLevel261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast
open Chambers.Affine Trine Chart Wheel
variable {w:Data} {F:ℝ→Data} {s t:ℝ} {n:ℕ}
theorem even_wander {f:Coeff} (hr:Rect f) (hm:f 4=0) (ht:∃p,tr f p≠0):
    ∃g:ℝ→Coeff,g 0=f ∧ ContinuousAt g 0 ∧ (∀u,Rect (g u)) ∧ (∀u,g u 4=0) ∧
    ∃ᶠ u in 𝓝 (0:ℝ),¬neutral (g u):=by
  refine ⟨Unfold.drift f,Unfold.drift_zero _,?_,even_drift hr,?_,Unfold.often ht⟩
  · unfold ContinuousAt;rw [Unfold.drift_zero];exact Unfold.drift_limit _
  intro u;simpa [Unfold.drift] using hm
theorem even_path (y:Data) (hr:y.Roots) (hy:y.m=0):
    ∃W:ℝ→Data,Data.Smooth W 0 ∧ W 0=y ∧ ∃ᶠ u in 𝓝 (0:ℝ),(W u).Roots ∧ Level (W u):=by
  have hm:y.f 4=0:=hr.shear.trans hy
  have ht:∃p,tr y.f p≠0:=by
    by_contra! hh
    have hp:=hh (0,0)
    have hq:=hh (1,0)
    rw [hr.trace] at hp hq
    linarith only [hr.k,hp,hq]
  obtain ⟨g,hg,hc,h₁,h₂,h₃⟩:=even_wander hr.chart.1 hm ht
  exact even_wind y hr hg hc h₁ h₂ h₃

theorem regular_even (h:Backing n s w) (hn:0<n) (hl:Plain w):
    ∃z,Backing n s z ∧ Plain z ∧ Level z ∧ JoinedIn U w.f z.f:=by
  let y:=even w
  have hr:y.Roots:=h.1.h.turn _
  obtain ⟨W,hW,h₀,hh⟩:=even_path y hr (even_m _)
  let G:=fun u=>(W u).skew w.m
  have hG:Data.Smooth G 0:=by
    rcases hW with ⟨hk,ha,hb,hC,hv,hd⟩;constructor <;>simp only [G,Data.skew] <;>fun_prop
  have hz:G 0=w:=by simp [G,h₀,y,even,Data.skew]
  have ht':∀ᶠ u in 𝓝 (0:ℝ),test (G u)<0 ∧ Plain (G u):=
    ((open_test hG).eventually_lt_const (by dsimp only;rw [hz];exact h.2.1)).and
    (((open_ell hG (hz.symm ▸ h.1.h)).eventually_ne (by rw [hz];exact hl.1)).and
    ((open_eve hG).eventually_ne (by rw [hz];exact hl.2)))
  obtain ⟨u,⟨hr,hh⟩,⟨hu,hp⟩,hj⟩:=(hh.and_eventually (ht'.and (h.1.kept hn hG hz))).exists
  obtain ⟨hn,hj,hg⟩:=hj (hr.turn w.m)
  refine ⟨G u,⟨hn,hu,?_⟩,hp,?_,hj⟩
  · apply pos_of_mul_pos_left _ (sq_nonneg (tr w.f w.q))
    nlinarith only [mul_pos h.2.2 hg]
  unfold Level;rw [show even (G u)=even (W u) from skew_even _ _];exact hh
end Chambers.Skies.Median.Coast
