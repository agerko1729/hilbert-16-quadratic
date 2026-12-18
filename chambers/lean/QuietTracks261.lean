import BoundedTurns261

/-! Both ends of every orbit obtained as a limit of circuit
connections are equilibria. -/
open Filter Set Function
open scoped Topology
noncomputable section
namespace Chambers.Limit
open Chambers.Oscillation

variable {B : FourCycles.Frame} {f : Coeff} {N : Network f} {A C : Space} {z : ℝ → Space}

theorem test_H {k : ℝ} {p : Space} (hw : 0 < p.2) :
    test B.v k p = (Ridge.H B p - k) * p.2 := by
  unfold test Ridge.H FourCycles.Frame.y FourCycles.wedge affine
  dsimp only
  field_simp

theorem quiet_track {v : Plane} (hv : v ≠ 0) (hb : ang f v = 0) (hz : N.Track A C z) :
    Quiet v z := by
  obtain ⟨B,rfl⟩ := FourCycles.Frame.exists_frame v hv
  rintro k a b c d e h₁ h₂ h₃ h₄ ha ⟨hb',hc,hd,he⟩
  by_cases hh : ∃ t, 0 < (z t).2
  · obtain ⟨t,ht⟩ := hh
    have hw := hz.orbit.height_pos ht
    have up (s) (h : 0 < test B.v k (z s)) : k < Ridge.H B (z s) := by
      rw [test_H (hw s)] at h
      exact sub_pos.mp (pos_of_mul_pos_left h (hw s).le)
    have down (s) (h : test B.v k (z s) < 0) : Ridge.H B (z s) < k := by
      rw [test_H (hw s)] at h
      exact sub_neg.mp (neg_of_mul_neg_left h (hw s).le)
    exact Ridge.no_zig hb hz hw ⟨a,b,c,d,e,h₁,h₂,h₃,h₄,(down b hb').trans (up a ha),
      (down b hb').trans (up c hc),(down d hd).trans (up c hc),(down d hd).trans (up e he)⟩
  push Not at hh
  obtain ⟨t,_,ht⟩ := intermediate_value_Ioo' h₁.le ((test_cont B.v k).comp hz.orbit.cont).continuousOn ⟨hb',ha⟩
  obtain ⟨_,s,hs⟩ := outer hv (hz.orbit.mem t) (le_antisymm (hh t) (hz.orbit.mem t).2) ht
  have hmem := hz.orbit.mem t
  rw [hs] at hmem
  have hc' : (s • B.v).1^2+(s • B.v).2^2=1 := by simpa using hmem.1
  apply hz.orbit.moving t
  rw [hs,boundary_vector hc',ang_scale,hb]
  simp

def connection (f : Coeff) (z : ℝ → Space) : Prop :=
  ∃ (N : Network f) (a b : Space), N.Track a b z

theorem connection.trajectory (h : connection f z) : Trajectory f z := by
  obtain ⟨_,_,_,h⟩ := h
  exact h.orbit

theorem track_shift (h : N.Track A C z) (a : ℝ) : N.Track A C (fun t => z (t+a)) :=
  ⟨⟨h.orbit.shift a,h.start.comp (tendsto_id.atBot_add tendsto_const_nhds),
    h.stop.comp (tendsto_id.atTop_add tendsto_const_nhds)⟩,h.left,h.right⟩

theorem connection.shift (h : connection f z) (a : ℝ) : connection f (fun t => z (t+a)) := by
  obtain ⟨N,x,y,h⟩ := h
  exact ⟨N,x,y,track_shift h a⟩

variable {ι : Type*} {l : Ultrafilter ι} {F : ι → Coeff} {x : ι → ℝ → Space}
def limiting (l : Ultrafilter ι) (F : ι → Coeff) (z : ℝ → Space) : Prop :=
  ∃ x : ι → ℝ → Space, (∀ᶠ n in (l:Filter ι), connection (F n) (x n)) ∧
    ∀ t, Tendsto (fun n => x n t) l (𝓝 (z t))

theorem limiting.quiet (h : limiting l F z) : ∃ v, v ≠ 0 ∧ Quiet v z := by
  obtain ⟨x,hz,hx⟩ := h
  choose V hV hV' using fun n => unit_root (F n)
  obtain ⟨v,hv,hv'⟩ := (isCompact_sphere 0 1).ultrafilter_le_nhds' (l.map V)
    (show ∀ᶠ n in (l:Filter ι), V n ∈ Metric.sphere 0 1 from Eventually.of_forall hV)
  have hn (q : Plane) (hq : q ∈ Metric.sphere 0 1) : q ≠ 0 := by rintro rfl; simp at hq
  refine ⟨v,hn _ hv,?_⟩
  rintro k e a b c d he ha hb hc he' ⟨ha',hb',hc',hd'⟩
  have hg : Continuous (fun u : Plane × Space => test u.1 k u.2) := by unfold test; fun_prop
  have hh (t : ℝ) : Tendsto (fun n => test (V n) k (x n t)) l (𝓝 (test v k (z t))) :=
    (hg.tendsto _).comp ((show Tendsto V l (𝓝 v) from hv').prodMk_nhds (hx t))
  have absurdity : ∀ᶠ n in (l:Filter ι), False := by
    filter_upwards [hz, (hh e).eventually (eventually_gt_nhds he'),
      (hh a).eventually (eventually_lt_nhds ha'),(hh b).eventually (eventually_gt_nhds hb'),
      (hh c).eventually (eventually_lt_nhds hc'),(hh d).eventually (eventually_gt_nhds hd')]
      with n h h' a' b' c' d'
    obtain ⟨N,a₀,b₀,hN⟩ := h
    exact quiet_track (hn _ (hV n)) (hV' n) hN k e a b c d he ha hb hc h' ⟨a',b',c',d'⟩
  exact absurdity.exists.choose_spec

theorem limiting.ends (h : limiting l F z) (hf : Tendsto F l (𝓝 f)) (hfin : (fixed f).Finite) :
    (∃ p ∈ fixed f, Tendsto z atBot (𝓝 p)) ∧ (∃ q ∈ fixed f, Tendsto z atTop (𝓝 q)) := by
  obtain ⟨v,hv,hv'⟩ := h.quiet
  obtain ⟨x,hx,hz⟩ := h
  have hs := Solution.of_limit (hx.mono fun _ h => h.trajectory.solution) hf hz
  exact ⟨hv'.end_bot hv hs hfin,hv'.end_top hv hs hfin⟩

end Chambers.Limit
