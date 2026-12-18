import AscendGeneric261
import FourCycles.PositiveDirections

/-! Perturbing the coefficient of the vertical square removes
an equality of the two saddle indices without moving the mark. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open Chambers.Affine
open Offset (Raw)
variable {p : Raw} {m : Plane}

def varyC (p : Raw) (m : Plane) (b : ℝ) : Raw := { p with C:=b, j:=p.j-m.2^2*(b-p.C) }
theorem varyC_eq (p : Raw) (m : Plane) : varyC p m p.C=p := by simp [varyC]
theorem varyC_cont (p : Raw) (m : Plane) : Continuous (fun b => (varyC p m b).make) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [Raw.make,varyC] <;> fun_prop
theorem varyC_eval (p : Raw) (m : Plane) (b : ℝ) : vel (varyC p m b).make m=vel p.make m := by
  ext <;> simp [vel,hom,varyC,Raw.make]
  ring

theorem varies (h : (p.make,m)∈fired) :
    ∀ᶠ b in 𝓝 p.C, ((varyC p m b).make,m)∈fired ∧ JoinedIn U p.make (varyC p m b).make := by
  have hc : Tendsto (fun b => (varyC p m b).make) (𝓝 p.C) (𝓝 p.make) := by
    simpa [varyC_eq] using (varyC_cont p m).tendsto p.C
  have hv : Continuous (fun f => tr f m) := by unfold tr;fun_prop
  have ht : 0<tr p.make m := by simpa using h.1.2
  have hz := (Capture.upper p.make h.2.1).mark h.2.1 h.1.1
  filter_upwards [hc.eventually (Duet.Hyper.near_join h.2.1),
    ((hv.tendsto _).comp hc).eventually (Ioi_mem_nhds ht),
    (hc.prodMk_nhds tendsto_const_nhds).eventually hz] with b hb ht hz
  have he := (varyC_eval p m b).trans h.1.1
  refine ⟨⟨⟨he,mul_pos ht zero_lt_one⟩,hb.target_mem,?_⟩,hb⟩
  rw [hz he]
  exact h.2.2

theorem larger_c (h : (p.make,m)∈fired) (hq : 0<p.q) (hk : p.q<1)
    (hg : 0<p.B^2+4*(1-p.q)*p.C) (hs : (Tests.chart p).score≤0) :
    ∃ c, 0<p.B^2+4*(1-p.q)*c ∧ (Tests.chart (varyC p m c)).score<0 ∧
      ((varyC p m c).make,m)∈fired ∧ JoinedIn U p.make (varyC p m c).make := by
  have hu : Continuous (fun c : ℝ => p.B^2+4*(1-p.q)*c) := by fun_prop
  have ht := (hu.continuousAt.eventually_mem (Ioi_mem_nhds hg)).and (varies h)
  obtain ⟨c,hc,hg,h₁,h₂⟩ := (eventually_mem_nhdsWithin.and
    (ht.filter_mono (show 𝓝[<] p.C≤𝓝 p.C from nhdsWithin_le_nhds))).exists
  refine ⟨c,hg,?_,h₁,h₂⟩
  apply lt_of_lt_of_le _ hs
  change (1-p.q)*(1+2*p.q)^2*c+p.q*(1+p.q)*p.B^2<(1-p.q)*(1+2*p.q)^2*p.C+p.q*(1+p.q)*p.B^2
  exact add_lt_add_left (mul_lt_mul_of_pos_left hc (by positivity)) _

theorem score_strict {c : FourCycles.Perko.Chart} (w : c.Roots) (hq : 0<c.q)
    (hk : c.q<1) (he : c.score<0) : w.params.θ<0 := by
  have hb := w.B_ne
  have hpos : 0<c.B^2*((1-c.q)*(1+2*c.q)^2) := by positivity
  have hid : w.params.θ*(c.B^2*((1-c.q)*(1+2*c.q)^2))=c.score := by
    dsimp only [FourCycles.Params.θ,FourCycles.Params.k,FourCycles.Perko.Chart.Roots.params,FourCycles.Perko.Chart.score]
    have hn : 1-c.q≠0 := (sub_pos.mpr hk).ne'
    field_simp
  exact neg_of_mul_neg_left (hid.trans_lt he) hpos.le

end Chambers.Ascend
