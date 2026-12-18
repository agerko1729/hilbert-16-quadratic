import AscendMirror261
import SecCeiling261
import BinestChart261
import LineInvariant261

/-! The mixed coefficient can be made nonzero by a perturbation
retaining the actual mark and its nest count. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open Chambers.Affine
open Offset (Raw)
variable {p : Raw} {m : Plane}

def adjust (p : Raw) (m : Plane) (b : ℝ) : Raw := { p with B:=b, j:=p.j-m.1*m.2*(b-p.B) }
theorem adjust_eq (p : Raw) (m : Plane) : adjust p m p.B=p := by simp [adjust]
theorem adjust_cont (p : Raw) (m : Plane) : Continuous (fun b => (adjust p m b).make) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [Raw.make,adjust] <;> fun_prop
theorem adjust_eval (p : Raw) (m : Plane) (b : ℝ) : vel (adjust p m b).make m=vel p.make m := by
  ext <;> simp [vel,hom,adjust,Raw.make]
  ring

theorem no_flat (h : (p.make,m)∈fired) : p.g≠0 := by
  intro hg
  have hl : Line.flat p.make := by simp [Line.flat,Raw.make,hg]
  have ht := hl.unique h.2.1
  have hs : (field p.make).nest m⊆(field p.make).cycles := fun _ hx => hx.1
  have hh : (3:ℕ∞)≤1 := (h.2.2.trans (encard_mono hs)).trans ht
  norm_num at hh

theorem mixed (h : (p.make,m)∈fired) :
    ∀ᶠ b in 𝓝 p.B, ((adjust p m b).make,m)∈fired ∧ JoinedIn U p.make (adjust p m b).make := by
  have hc : Tendsto (fun b => (adjust p m b).make) (𝓝 p.B) (𝓝 p.make) := by
    simpa [adjust_eq] using (adjust_cont p m).tendsto p.B
  have hv : Continuous (fun f => tr f m) := by unfold tr;fun_prop
  have ht : 0<tr p.make m := by simpa using h.1.2
  have hz := (Capture.upper p.make h.2.1).mark h.2.1 h.1.1
  filter_upwards [hc.eventually (Duet.Hyper.near_join h.2.1),
    ((hv.tendsto _).comp hc).eventually (Ioi_mem_nhds ht),
    (hc.prodMk_nhds tendsto_const_nhds).eventually hz] with b hb ht hz
  have he := (adjust_eval p m b).trans h.1.1
  refine ⟨⟨⟨he,mul_pos ht zero_lt_one⟩,hb.target_mem,?_⟩,hb⟩
  rw [hz he]
  exact h.2.2

theorem mixed_b {P : ℝ → Prop} (h : (p.make,m)∈fired) (hP : ∀ᶠ b in 𝓝 p.B, P b) :
    ∃ b, b≠0 ∧ P b ∧ ((adjust p m b).make,m)∈fired ∧ JoinedIn U p.make (adjust p m b).make := by
  have hv := hP.and (mixed h)
  by_cases hh : p.B=0
  · rw [hh] at hv
    exact (eventually_mem_nhdsWithin.and (hv.filter_mono (show 𝓝[≠] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))).exists
  exact ⟨p.B,hh,hv.self_of_nhds⟩

end Chambers.Ascend
