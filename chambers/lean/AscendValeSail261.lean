import AscendValeStrip261
import AscendValeBranch261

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

open Peak (tail tail_le)
variable {f : Coeff} {b : Bool}
def depth (z : Patch) := height (form z) (base (form z))

@[simp] theorem depth_zero (h : Mark p) : depth (code p)=0 := by
  change p.j-ceiling p p.A p.e=0;rw [h.ceiling,sub_self]
@[simp] theorem depth_same (d : Base) (z : Patch) (t : ℝ) :
    depth (forward d z t)=depth z := tether d (form z) t

theorem port {v : Patch} (h : Index (form v)) (hd : depth v=0)
    (hs : v∈closure (dock f b)) : Gate f b (form v) := by
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp hs
  have ha := Area.closed (q:=form ∘ z) h ht (Eventually.of_forall fun n => (hz n).2.1.2.1)
  have hv : (form v).α=0 := by
    rw [Params.α,height_eq ha.range,←depth,hd];simp
  exact ⟨⟨ha,hv⟩,hs⟩

theorem travel_dock {u : ℝ → Patch} (h₀ : u 0∈dock f b) (hs : 0≤s)
    (hc : ContinuousOn u (Icc 0 s)) (hh : ∀ t∈Ioc 0 s,Win (form (u t)) ∧ side (form (u t)) b) :
    u s∈dock f b := by
  let g := fun t => model (form (u t))
  have hu (t : ℝ) (ht : t∈Icc 0 s) : Win (form (u t)) ∧ side (form (u t)) b := by
    rcases ht.1.eq_or_lt with he|he
    · rw [←he];exact h₀.2
    exact hh t ⟨he,ht.2⟩
  have hg : ContinuousOn g (Icc 0 s) := by
    intro t ht;exact (model_cont (hu t ht).1.2.1.toIndex).comp_continuousWithinAt (hc t ht)
  have hp := ((convex_Icc (0:ℝ) s).isPathConnected ⟨0,le_rfl,hs⟩).image' hg
  have hv : JoinedIn U (g 0) (g s) :=
    (hp.joinedIn _ (mem_image_of_mem _ ⟨le_rfl,hs⟩) _ (mem_image_of_mem _ ⟨hs,le_rfl⟩)).mono
      (image_subset_iff.mpr (fun t ht => (hu t ht).1.1))
  exact ⟨h₀.1.trans hv,hu s ⟨hs,le_rfl⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : E × ℝ → Patch} {x : E} {P : Set E}

theorem sail (h : Mark p) (ht : x∈closure P) (hw : ∀ y∈P,A (y,0)∈dock f b)
    (ha : AnalyticAt ℝ A (x,0)) (he : A (x,0)=code p)
    (hd : ∀ᶠ s in 𝓝 0,depth (A (x,s))=0)
    (hu : ∀ᶠ z in 𝓝 (x,(0:ℝ)), z.1∈P → 0<z.2 → Win (form (A z)) ∧ side (form (A z)) b) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),Gate f b (form (A (x,s))) := by
  have hi := Index.stays (v:=code p) h.toArea.toIndex
  rw [←he] at hi
  obtain ⟨T,hT,H⟩ := Motion.duration (ha.eventually_analyticAt.and ((ha.continuousAt.eventually hi).and hu))
  filter_upwards [Ioo_mem_nhdsGT hT,hd.filter_mono nhdsWithin_le_nhds] with s hs hd
  have hc := H.self_of_nhds s (Ioo_subset_Icc_self hs)
  apply port hc.2.1 hd
  obtain ⟨u,hv,hl⟩ := mem_closure_iff_seq_limit.mp ht
  have hh := hc.1.continuousAt.tendsto.comp (hl.prodMk_nhds (tendsto_const_nhds (x:=s)))
  apply mem_closure_of_tendsto hh
  filter_upwards [hl.eventually H] with i hi
  apply travel_dock (u:=fun t=>A (u i,t)) (hw _ (hv i)) hs.1.le
  · intro t ht
    exact ((hi t ⟨ht.1,ht.2.trans hs.2.le⟩).1.continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  exact fun t ht => (hi t ⟨ht.1.le,ht.2.trans hs.2.le⟩).2.2 (hv i) ht.1

end Chambers.Ascend.Basin.Vale
