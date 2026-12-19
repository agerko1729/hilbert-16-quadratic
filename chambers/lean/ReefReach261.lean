import ReefSign261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Reef
open Offset (Raw)
variable {q B C d τ:ℝ}
open FourCycles.Confinement (Signed ZeroTrace HasRay LyapOrder)
variable {z:Space} {w:Site} {i:Kind}
namespace Lens
open RootsChart
variable {f:Coeff}
theorem axis_birth (hz:z∈Domain i):∃ᶠ a in 𝓝 (center z),Strikes i a ∧ a.1.1.1=z:=by
  obtain ⟨H⟩:=(Domain.home hz).flat.sectionFlow
  obtain ⟨s⟩:=solve (Domain.home hz) (Domain.away hz) H
  exact s.enter.frequently (((mem_closure_iff_frequently.mp (column hz)).and_eventually (s.shoots hz)).mono fun _ h=>⟨h.2 h.1.1,h.1.2⟩)
theorem Label.reach (hf:Label f i z) (hz:z∈Domain i):∃ε>0,∀ᶠ w in 𝓝 (axis z),
    w.1∈Domain i → 0<w.2.2*i.s → G w∈U → Little (G w) mark ε → JoinedIn U f (G w):=by
  have ht:Tendsto (fun a:Site×ℝ=>target a.1 a.2) (𝓝 (axis z,0)) (𝓝 (center z)):=
    (show Continuous (fun a:Site×ℝ=>target a.1 a.2) from by unfold target;fun_prop).tendsto _
  obtain ⟨ε,hε,hg⟩:=FourCycles.Confinement.prod_radius (ht.eventually (hf.scope hz))
  refine ⟨ε,hε,?_⟩
  filter_upwards [hg,(Domain.home hz).stable,Domain.guarded hz] with w hg h hb hw hd he hl
  obtain ⟨r,hr,hh⟩:=strike h (hb hw hd).2.1 he hw hd hl
  exact hg r (by rw [abs_of_pos hr.1];exact hr.2) hh
theorem Label.born (hf:Label f i z) (hz:z∈Domain i) {ε:ℝ} (he:0<ε):
    ∃ᶠ w in 𝓝 (axis z),w.1=z ∧ 0<w.2.2*i.s ∧ JoinedIn U f (G w) ∧ Little (G w) mark ε:=by
  have ht:Tendsto read (𝓝 (center z)) (𝓝 (axis z)):=(readC _).continuousAt
  apply ht.frequently
  apply ((axis_birth hz).and_eventually ((hf.scope hz).and (small hz he))).mono
  exact fun _ h=>⟨h.1.2,h.1.1.2.2.1,h.2.1 h.1.1,(h.2.2 h.1.1).2⟩
end Lens
end Chambers.Rock.Reef