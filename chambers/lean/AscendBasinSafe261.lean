import AscendBasinUnique261
import AscendApex261

/-! For three strict crossing tests the only possible obstructions
are a finite saddle collision or a saddle network. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles Confinement
open Bautin (model)
variable {p : Params} {m : Plane} {G : Orbit} {L I J R E : ℝ}

theorem encloses (hp : p.field.PeriodicOrbit G) : ∃ z,p.field.eval z=0 ∧ Surrounds G z := by
  obtain ⟨z,hz,hu,⟨T,hT,hp⟩,rfl⟩ := hp
  exact (show Loop p.field from ⟨z,hz,hu,T,hT,hp⟩).encloses

theorem around (s : Stack p m) (h : SinkSide p) (hg : p.field.PeriodicOrbit G) : Surrounds G m := by
  by_contra hn
  obtain ⟨a,ha,hs⟩ := encloses hg
  have ht := (area h s).other_trace ha s.low.zero s.low.pos (good_det s.good).le
    (fun he => hn (he ▸ hs))
  have hc := strong_orbit hg ha (horiz p) ht hs
  have hm : G∉p.field.nest m := fun hv => hn hv.2.2
  have hu : (insert G (p.field.nest m)).encard≤p.field.cycles.encard :=
    encard_mono (insert_subset hc.1 (fun _ hx => hx.1))
  rw [encard_insert_of_notMem hm] at hu
  have hv : (4:ℕ∞)≤(p.field.nest m).encard+1 := by
    convert add_le_add_right s.count 1 using 1 <;> norm_num [add_comm]
  exact h.no_four (le_antisymm (theorem_1_1 p.field).2.1 (hv.trans hu))

def Clear (p : Params) := SimpleZeros (model p) ∧ ¬circuit (model p)
theorem Clear.zone (h : Clear p) (hi : ¬badInfinity (model p)) :
    ∀ᶠ u in 𝓝 (base p), Clear (fit p u) := by
  have hv : Tendsto (fun u => model (fit p u)) (𝓝 (base p)) (𝓝 (model p)) := (fit_cont p).tendsto _
  exact hv.eventually ((Zeros.simple_persists (leading_of_good_infinity hi) h.1).and
    (Limit.simple_no_circuit h.1 hi h.2))

theorem Area.finite (h : Area p) (hs : SimpleZeros (model p))
    (he : p.field.eval m=0) (ht : p.field.trace m≠0) (hy : 0<m.2) (hd : 0<p.field.det m) :
    ¬badFinite (model p) := by
  rintro ⟨x,hx,hw|⟨_,hw⟩⟩
  · exact hs x hx hw
  rw [←evalu] at hx
  rw [←trace] at hw
  by_cases hu : x=m
  · exact ht (hu ▸ hw)
  exact h.other_trace hx he hy hd.le hu hw

theorem Waves.safe (w : Waves p m L I J R) (h : Index p) (ha : 0<p.A) (hb : 0≤p.β)
    (hc : Clear p) : model p∈U ∧ Area p ∧ Nonempty (Stack p m) := by
  obtain ⟨s,_⟩ := w.roots
  have hi := h.sink ha hb s w.sink
  have hu := area hi s
  refine ⟨(regular_iff _).mpr ?_,hu,⟨s⟩⟩
  rintro (he|he|he|he)
  · exact hu.finite hc.1 w.zero s.strong w.pos (good_det s.good) he
  · exact hu.infinity he
  · apply Capture.nonneutral_of_hyperbolic _ he
    simp only [model_field]
    exact fun G hG => w.upper hi.mode hG (around s hi hG)
  exact hc.2 he

theorem Peak.attach (h : Peak p E) (hc : Clear h.chart) (ht : h.chart.field.trace h.src=0)
    (hm : Hopf.first (model h.chart) h.src=0) (hs : Focused.strength h.chart=5)
    {x : U} (hj : JoinedIn U x.val (-(model p))) : ConnectedComponents.mk x∈Bautin.attached := by
  obtain ⟨hv,hw⟩ := h.range.at_vertex h.zero h.upper ht
  rw [hv] at hm
  have hg : (-(model h.chart),h.src)∈Bautin.Cleared := by rw [hv];exact hw.cleared hm hs hc.1 hc.2
  apply Bautin.attached_of_reach hg
  apply mem_closure_of_tendsto (h.lands.fst_nhds.neg.prodMk_nhds h.marks)
  apply Eventually.of_forall
  intro n
  have he := (h.members n).2.2.1
  exact ⟨backward (h.nests n) he.target_mem (h.sink n),hj.trans (flipped_path _ he)⟩

end Chambers.Ascend.Basin
