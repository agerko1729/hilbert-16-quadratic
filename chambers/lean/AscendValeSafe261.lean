import AscendValeSample261
import AscendValeLocal261
import AscendValeSeptic261
import AscendValeGlobal261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

open FourCycles.Confinement (Signed ZeroTrace LyapOrder)
open FourCycles.Confinement.Hopf (Half localNest)
open FourCycles.Focus.General (mode D4 D6 D8 F4 F6 F8 order)
open RootsChart
variable {a : Patch → Plane} {H : Signed (field (model p)) (vertex p)} {B : Half H}

variable {f : Coeff} {b : Bool} {v : ℝ}

theorem Gate.escape (h : Gate f b p) (hs : Septic p) (c : Crash p v) :
    ∃ q,Gate f b q ∧ Septic q ∧ SimpleZeros (model q) := by
  obtain ⟨a,ha⟩ := pin h.toMark
  obtain ⟨H⟩ := (point_trace h.toMark).sectionFlow
  obtain ⟨B⟩ := FourCycles.Confinement.Hopf.build_half H (point_trace h.toMark)
  obtain ⟨F,hF,hc,he,hl,hr⟩ := solution (b:=b) h.toMark hs ha B
  let x : Key := (code p,0)
  let P := {z∈fits B a f b | F (z,0)=z.1}
  have hm : ∀ᶠ t in 𝓝 (0:ℝ), Mark (form (F (x,t))) ∧ Septic (form (F (x,t))) := by
    have ht : Tendsto (fun t : ℝ=>sign b*t) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun t : ℝ=>sign b*t) by fun_prop).tendsto 0
    filter_upwards [hl,ht.eventually (stroll_is h.toMark hs)] with t he hi
    rw [show F (x,t)=_ from he];exact hi
  have hv : signed b (deriv (fun t => well (form (F (x,t))) v) 0) := by
    have hh : (fun t => well (form (F (x,t))) v) =ᶠ[𝓝 0] fun t => well p v+sign b*t*premium p v := by
      filter_upwards [hl] with t ht
      rw [show F (x,t)=_ from ht,stroll,mold_well h.toMark hs.1]
    have hd := (((hasDerivAt_id' (0:ℝ)).const_mul (sign b)).mul_const (premium p v)).const_add (well p v)
    rw [hh.deriv_eq,hd.deriv]
    have hp := premium_pos h.toMark hs.1 c.low
    cases b <;> simpa [signed,sign] using hp
  have hw := side_step (x:=x) h.toMark.toArea c hc hF hv
  have hk : Tendsto (fun z : Key × ℝ => (F z,z.1.2)) (𝓝 (x,0)) (𝓝 x) := by
    simpa only [x,hF] using (hc.continuousAt.prodMk continuousAt_fst.snd).tendsto
  have hh : ∀ᶠ s in 𝓝[>] (0:ℝ),Gate f b (form (F (x,s))) := by
    apply row (P:=P) h.toMark (h.samples hs ha B he) (fun y hy=>hy.2.symm ▸ hy.1.1) hc hF
      (hm.mono fun t ht=>depth_zero ht.1)
    filter_upwards [hw,hr,hk.eventually (nearby_three (b:=b) h.toMark hs ha B)] with z ht hr hg hz hp
    have hi := ht hp (.inr (hz.2.symm ▸ hz.1.1.2.2))
    exact ⟨hg hz.1.2.1 hr hi,hi⟩
  have hu : ContinuousAt (fun s : ℝ=>(x,s)) 0 := by fun_prop
  obtain ⟨s,hg,hi,hj,hp⟩ := (hh.and ((hm.filter_mono nhdsWithin_le_nhds).and
    (((hu.eventually hw).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin))).exists
  refine ⟨_,hg,hi.2,?_⟩
  exact hi.1.toArea.open_side hi.1.zero hi.1.toArea.pos hi.1.positive (hj hp (.inl rfl))

theorem Landing.attached {x : U} (h : Landing f b) (hj : JoinedIn U x.val (-f)) :
    ConnectedComponents.mk x∈Bautin.attached := by
  obtain ⟨p,h,hs⟩ := h
  by_cases hh : SimpleZeros (model p)
  · exact h.cleared hj hs.1 hs.2 (septic_clear h.toMark hs hh)
  obtain ⟨v,c⟩ := h.toMark.toArea.crash h.toMark.zero h.toMark.range.1 h.toMark.positive hh
  obtain ⟨q,hg,hq,hm⟩ := h.escape hs c
  exact hg.cleared hj hq.1 hq.2 (septic_clear hg.toMark hq hm)

end Chambers.Ascend.Basin.Vale
