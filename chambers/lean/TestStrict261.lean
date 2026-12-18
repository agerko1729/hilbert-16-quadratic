import TestPeriods261
import Sections261

/-! In the negative-index chart the algebraic test gives a weak
inequality on the residue. Strict hyperbolicity permits a constant
perturbation that makes the inequality strict at the original field. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Tests
open FourCycles
variable {p : Params} {G : Orbit} {m : Plane}

def slide (p : Params) (u : ℝ) := {p with j := p.j-u}

theorem slide_lim (p : Params) :
    Tendsto (fun u => Flow.coefficients (slide p u).field) (𝓝 0) (𝓝 (Flow.coefficients p.field)) := by
  have hc : Continuous (fun u => Flow.coefficients (slide p u).field) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [Flow.coefficients,Params.field,slide] <;>
      first | exact continuous_const | constructor <;> fun_prop
  simpa [slide] using hc.tendsto 0

theorem slide_alpha (p : Params) (u : ℝ) :
    (slide p u).α = p.α + u/(1+p.A) := by
  simp only [slide,Params.α,Params.R,Params.xNull]; ring

theorem negative_alpha (hp : p.oneDirection) (hq : p.q < 0) (hG : G ⊆ upperHalfPlane)
    (he : p.field.PeriodicOrbit G) : p.α < 0 := by
  obtain ⟨s⟩ := Retention.section_exists he
  have hm := (one_multiplier hp hq hG (s.return_at he)).2
  have hh : p.field.hyperbolic G := ⟨_,_,s.return_at he,hm.ne⟩
  have ho : IsOpen upperHalfPlane := isOpen_lt continuous_const continuous_snd
  obtain ⟨_,_,_,ht⟩ := Capture.uniform hh he ho hG
  have hu := ((slide_lim p).eventually ht).filter_mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  obtain ⟨u,hu',hu⟩ := (hu.and self_mem_nhdsWithin).exists
  rw [Flow.field_coefficients] at hu'
  obtain ⟨J,_,⟨_,_,hQ,_⟩,hj,_⟩ := hu'
  have ha := (one_multiplier (p:=slide p u) hp hq hj hQ).1
  rw [slide_alpha] at ha
  linarith only [ha,div_pos (show 0<u from hu) (show 0<1+p.A by linarith [hp.1])]

def Signed (F : Field) (m : Plane) (s : ℝ) : Prop :=
  (F.nest m).Subsingleton ∧
    ∀ G, F.PeriodicOrbit G → Surrounds G m →
      0 < s * F.trace m ∧ ∀ P r, ReturnAt F G P r → s * (deriv P r - 1) < 0

theorem one (h : p.oneDirection) (hq : p.q < 0) (he : p.field.eval m = 0)
    (hm : 0 < m.2) : Signed p.field m 1 := by
  refine ⟨ChamberInputs.one_opposite_unique h hm,?_⟩
  intro G hp hs
  obtain ⟨ha,_,hh,_⟩ := sides (p.saddleRange_of_cases (.inr h)) he hm hp hs
  refine ⟨by rw [one_mul]; exact hh (negative_alpha h hq ha hp),?_⟩
  intro P r ht
  rw [one_mul,sub_neg]; exact (one_multiplier h hq ha ht).2

theorem three (h : p.indefinite) (hb : p.β ≤ p.θ)
    (he : p.field.eval m = 0) (hm : 0 < m.2) : Signed p.field m (-1) := by
  have hr := p.saddleRange_of_cases (.inl h)
  have hk (hg : Saddle.matched p) : 0 < p.α :=
    lt_of_not_ge fun hh => (Saddle.source_test p h hh hg).1.not_ge hb
  constructor
  · intro x hx y hy
    have a := Saddle.regular_nest hr hm
    exact a.unique h (hk (a.matched ⟨x,hx⟩)) hb hx hy
  intro G hp hs
  obtain ⟨ha,hg,_,hu⟩ := sides hr he hm hp hs
  refine ⟨by linarith only [hu (hk hg)],?_⟩
  intro P r ht
  linarith only [(three_multiplier h hb ha ht).2]

end Chambers.Tests
