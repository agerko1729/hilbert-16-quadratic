import NeutralSection261
import Physical261

/-! Varying just the two constant coefficients transversely
to divergence avoids neutral periodic orbits for all but
countably many parameters. -/
open Set Filter Function TopologicalSpace
open scoped Topology
noncomputable section
namespace FourCycles.Retention
variable {F : Field}

theorem drift_add (F : Field) (u v : ℝ) : driftField (driftField F u) v=driftField F (u+v) := by
  simp [driftField,perturb,Affine.perturb,vx,vy,divergence,Affine.scale,Affine.add,Affine.const]
  ring_nf
  trivial

theorem drift_trace (F : Field) (u : ℝ) (p : Plane) : (driftField F u).trace p=F.trace p := by
  simp [driftField,perturb,Affine.perturb,vx,vy,divergence,Affine.scale,Affine.add,Affine.const,Field.trace,Poly.dx,Poly.dy]

def singularTriples (F : Field) : Set ((ℝ × ℝ) × Plane) :=
  {x | ∃ G, (driftField F x.1.1).PeriodicOrbit G ∧ ¬(driftField F x.1.1).hyperbolic G ∧
    x.2 ∈ G ∧ ∃ S : Section (driftField F x.1.1) G, S.T=x.1.2}

theorem drift_local (hn : ∃ q, F.trace q≠0) {x : (ℝ × ℝ) × Plane} (hx : x ∈ singularTriples F) :
    ∀ᶠ y in 𝓝 x, y ∈ singularTriples F → y.1.1=x.1.1 := by
  obtain ⟨G,hG,hg,hp,S,ht⟩ := hx
  have ha : ∃ q, (driftField F x.1.1).trace q≠0 := by simpa only [drift_trace] using hn
  let H := fun w : (ℝ × ℝ) × Plane => ((w.1.1-x.1.1,w.1.2),w.2)
  have he : H x=((0,S.T),x.2) := by simp [H,ht]
  have hc : Continuous H := by unfold H;fun_prop
  have hu := S.drift_near hG ha hg hp
  rw [←he] at hu
  filter_upwards [(hc.tendsto x).eventually hu] with y hy hh
  obtain ⟨J,hJ,hj,hp,R,hr⟩ := hh
  obtain ⟨z,hz,ht,hsub⟩ := R.realizes
  rw [hr] at ht
  have he : driftField (driftField F x.1.1) (H y).1.1=driftField F y.1.1 := by
    rw [drift_add,show x.1.1+(H y).1.1=y.1.1 by unfold H;ring]
  rw [he] at hy
  exact sub_eq_zero.mp (hy J hJ hj z hz ht hsub hp)

def singularTimes (F : Field) : Set ℝ :=
  {t | ∃ G, (driftField F t).PeriodicOrbit G ∧ ¬(driftField F t).hyperbolic G}

theorem drift_countable (hn : ∃ q, F.trace q≠0) : (singularTimes F).Countable := by
  let S := singularTriples F
  let P := fun x : (ℝ × ℝ) × Plane => x.1.1
  let A := fun x => {y | P y=P x}
  have ha : ∀ x ∈ S, A x ∈ 𝓝[S] x := by
    intro x hx
    exact eventually_nhdsWithin_iff.mpr (drift_local hn hx)
  obtain ⟨Q,_,hc,hsub⟩ := countable_cover_nhdsWithin ha
  apply (hc.image P).mono
  rintro t ⟨G,hG,hn⟩
  obtain ⟨R⟩ := section_exists hG
  have hmem : ((t,R.T),R.B.pt) ∈ S := ⟨G,hG,hn,R.pt_mem,R,rfl⟩
  obtain ⟨q,hq,he⟩ := mem_iUnion₂.mp (hsub hmem)
  exact ⟨q,hq,he.symm⟩

end FourCycles.Retention
