import InletLane261

/-! Horizontal first returns with the coefficient and
launch radius varying. Transversality and uniqueness of
the positive ray crossing follow from the radial guard. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet.Route
open Wheel Chambers.Affine
open FourCycles (Loop ReturnAt)
variable {L : Route} {t x : ℝ} {K : Set Plane}
abbrev ray := FourCycles.Rotation.ray
def hit (L : Route) (t x y : ℝ) := (field (L.F t)).FirstHit ray (peg x) (peg y)

theorem vertical (ht : t∈L.interval) (hx : 0<x) :
    0<((field (L.F t)).eval (peg x)).2 := by
  have hs := L.up _ ht _ hx
  simp [spin,peg,wedge] at hs
  rw [field_eval]
  exact pos_of_mul_pos_right hs hx.le

theorem Crossing.hit (h : L.Crossing t x K) : L.hit t x x := by
  have hp := h.rim.1
  obtain ⟨w,hw,⟨a,b,hab⟩,⟨T,hT,ht⟩,he⟩ := h.periodic
  rw [←he] at hp
  obtain ⟨s,hs⟩ := hp
  let z := fun t => w (t+s)
  have h₀ : z 0=peg x := by simpa [z] using hs
  have hz : (field (L.F t)).Solution z := by
    intro t
    have hh := (hw (t+s)).scomp t ((hasDerivAt_id' t).add_const s)
    rw [one_smul] at hh;exact hh
  have hper : Periodic z T := by intro u;simpa only [z,add_right_comm] using ht (u+s)
  have hm : z (a-s)≠z (b-s) := by simpa [z] using hab
  let A : Loop (field (L.F t)) := ⟨z,hz,⟨_,_,hm⟩,T,hT,hper⟩
  obtain ⟨P,hP,hz',hno⟩ := FourCycles.Retention.first_period A
  have h₁ : z P=peg x := by simpa [h₀] using (show z (0+P)=z 0 from hz' 0)
  refine ⟨P,hP,z,h₀,h₁,fun u _ => hz u,?_⟩
  intro u hu hr
  have hi : z u∈K := by rw [←he];exact mem_range_self _
  have hk : peg (z u).1=z u := Prod.ext rfl hr.2.symm
  have hj := peg_unique hr.1 h.positive (hk.symm ▸ h.guard.orbit_rim h.periodic hi) h.rim
  apply hno u hu
  change z u=z 0
  rw [h₀,←hj,hk]

theorem hit.cross (ht : t∈L.interval) (hx : 0<x) (h : L.hit t x x) : ∃ K, L.Crossing t x K := by
  obtain ⟨T,hT,z,h₀,h₁,hd,hno⟩ := h
  obtain ⟨u,hu,hper,he,_⟩ := FourCycles.Field.extend_closed hT (h₁.trans h₀.symm) hd
  have hu' : u 0=peg x := (he ⟨le_rfl,hT.le⟩).trans h₀
  have hm : u (T/2)≠u 0 := by
    rw [he (show T/2∈Icc 0 T by constructor <;> linarith),hu']
    intro e
    apply hno (T/2) ⟨by linarith,by linarith⟩
    rw [e];exact ⟨hx,rfl⟩
  have hG : (field (L.F t)).PeriodicOrbit (range u) := ⟨u,hu,⟨_,_,hm⟩,⟨T,hT,hper⟩,rfl⟩
  exact ⟨_,ht,hx,hG,(L.guard ht hG (L.polar _ ht _ hG _ hx ⟨0,hu'⟩)).orbit_rim hG ⟨0,hu'⟩⟩

theorem Crossing.local_return (h : L.Crossing t x K) :
    ∃ P : ℝ × ℝ → ℝ, ReturnAt (field (L.F t)) K (fun y => P (t,y)) x ∧
      ∀ᶠ w in 𝓝 (t,x), ContinuousAt P w ∧ 0<P w ∧ L.hit w.1 w.2 (P w) := by
  obtain ⟨T,hT,z,h₀,h₁,hz,hi⟩ := h.hit
  have hn := (vertical h.ht h.positive).ne'
  obtain ⟨H⟩ := FourCycles.Rotation.ray_section_flow hT h.positive h.positive
    ((field_eval _ _).trans (L.rotor _ h.ht).base) h₀ h₁ hz hi hn hn
  let d : ℝ × ℝ → FourCycles.Flow.Data := fun w => (FourCycles.Flow.coefficients (field (L.F w.1)),peg w.2)
  let Q := fun p => H.flow (p,H.time p)
  let P := fun w => (Q (d w)).1
  have he : d (t,x)=(FourCycles.Flow.coefficients (field (L.F t)),z 0) := by rw [h₀]
  have hd : Continuous d := (physical_params.comp (L.cont.comp continuous_fst)).prodMk
    (continuous_snd.prodMk continuous_const)
  have hQ : AnalyticAt ℝ Q (d (t,x)) := by rw [he];exact H.analytic_end
  have hc : ContDiffAt ℝ 3 (fun y => P (t,y)) x := by
    have hv : ContDiffAt ℝ 3 (fun y => d (t,y)) x := by dsimp [d,peg];fun_prop
    exact ((hQ.contDiffAt.comp x hv).fst)
  have hw : ∀ᶠ w in 𝓝 (t,x), ContinuousAt P w ∧ 0<P w ∧ L.hit w.1 w.2 (P w) := by
    have hf := H.first
    rw [←he] at hf
    have hm := continuousAt_snd.eventually_const_lt (show 0<(t,x).2 from h.positive)
    filter_upwards [(hd.tendsto _).eventually hf,(hd.tendsto _).eventually hQ.eventually_analyticAt,hm]
      with w hhit hc hm
    obtain ⟨hh,hs⟩ := hhit ⟨hm,rfl⟩
    have hpeg : Q (d w)=peg (P w) := Prod.ext rfl hh.2
    change (FourCycles.Flow.field (FourCycles.Flow.coefficients (field (L.F w.1)))).FirstHit ray
      (peg w.2) (Q (d w)) at hs
    rw [FourCycles.Flow.field_coefficients,hpeg] at hs
    exact ⟨(hc.continuousAt.comp hd.continuousAt).fst,hh.1,hs⟩
  have hP : P (t,x)=x := by
    unfold P Q
    rw [he,H.time_eq,H.agrees _ ⟨hT.le,le_rfl⟩,h₁];rfl
  refine ⟨P,⟨h.periodic,hP,hc,peg,0,x+1,⟨h.positive,lt_add_one _⟩,h.rim.1,by unfold peg;fun_prop,
    fun _ _ _ _ e => congrArg Prod.fst e,?_,?_⟩,hw⟩
  · have hd : deriv peg x=(1,0) := ((hasDerivAt_id' x).prodMk (hasDerivAt_const x (0:ℝ))).deriv
    rw [hd]
    simpa [FourCycles.wedge] using hn
  have ht : Tendsto (fun y : ℝ => (t,y)) (𝓝 x) (𝓝 (t,x)) := tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually hw,hc.continuousAt.eventually_lt_const (hP.trans_lt (lt_add_one _))] with y hy hy'
  obtain ⟨T,hT,v,h₀,h₁,hv,hn⟩ := hy.2.2
  refine ⟨⟨hy.2.1,hy'⟩,T,hT,v,h₀,h₁,hv,?_⟩
  rintro u hu ⟨r,hr,he⟩;exact hn u hu (he ▸ (show peg r∈ray from ⟨hr.1,rfl⟩))

end Chambers.Sct.Inlet.Route
