import AscendValeTravel261
import AscendValeFold261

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

variable {f : Coeff} {b : Bool} {q : Params}
def point (v : Plane) (w : Patch × ℝ) : Patch :=
  let z := w.1
  let a := way z.1 v w.2
  (a,z.2.1,z.2.2.1,depth z+ceiling (sheet₀ a) z.2.1 z.2.2.1)

@[simp] theorem point_zero (v : Plane) (z : Patch) : point v (z,0)=z := by
  simp only [point,way_from]
  have hs : depth z=z.2.2.2-ceiling (sheet₀ z.1) z.2.1 z.2.2.1 := rfl
  rw [hs,sub_add_cancel]

@[simp] theorem point_depth (v : Plane) (w : Patch × ℝ) : depth (point v w)=depth w.1 := by
  let a := way w.1.1 v w.2
  let S := ceiling (sheet₀ a) w.1.2.1 w.1.2.2.1
  change depth w.1+S-S=depth w.1
  exact add_sub_cancel_right _ _

theorem point_reg (v : Plane) (hi : Index p) : AnalyticAt ℝ (point v) (code p,0) := by
  have h₁ : 1+2*(code p,(0:ℝ)).1.1.1≠0 := hi.bank.ne'
  have h₂ : 1+2*(way (code p,(0:ℝ)).1.1 v (code p,(0:ℝ)).2).1≠0 := by rw [way_from];exact h₁
  have hh : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun w : Patch × ℝ => way w.1.1 v w.2) (code p,0) := by unfold way;fun_prop
  apply ContDiffAt.analyticAt
  change ContDiffAt ℝ _ (fun w => point v w) _
  simp only [point,depth,height,base,ceiling,sheet₀,form,Params.t]
  fun_prop (disch := first |exact h₁|exact h₂)

theorem Gate.advance (h : Gate f b p) (hs : side p b) (hv : Breach p (vertex p)) (v : Plane) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),Gate f b (form (point v (code p,s))) := by
  obtain ⟨a,ha⟩ := pin h.toMark
  have hi := h.toMark.toArea.toIndex
  have hm := ((nearby_win (b:=b) h.toMark ha).and (side_cont hi hs)).and (hv.stay hi ha h.toMark.zero)
  have hw := point_reg v hi
  rw [←point_zero v (code p)] at hm
  apply sail h.toMark h.enters (A:=point v) (by simp) hw (point_zero v (code p))
    (Eventually.of_forall fun _ => (point_depth ..).trans (depth_zero h.toMark))
  filter_upwards [hw.continuousAt.eventually hm] with z hz ht _
  exact ⟨hz.1.1 ((point_depth ..).trans_lt (dock_depth ht)) hz.1.2 hz.2,hz.1.2⟩

theorem improve (h : Gate f b p) (hg : 0<Shelf.grade p) (hs : side p b) (hv : Breach p (vertex p))
    (hq : 0<q.q) (hx : angle p∈box q) (he : angle p≠goal q) {W : ℝ} (hl : tag p<W) :
    ∃ u, Gate f b u ∧ Contact u ∧ angle u∈box q ∧ tag u<W ∧ rise (angle p)<rise (angle u) := by
  let v := goal q
  have hi := h.toMark.toArea.toIndex
  have hm := ((grade_cont hi).eventually_mem (Ioi_mem_nhds hg)).and
    ((tag_cont h.toMark.toArea).eventually_mem (Iio_mem_nhds hl))
  have ht : Tendsto (fun t=>point v (code p,t)) (𝓝[>] (0:ℝ)) (𝓝 (code p)) := by
    have hp := (point_reg v hi).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
    simpa only [Function.comp_def,id_eq,point_zero] using hp.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨t,hT,⟨hg,hl⟩,ht⟩ := ((h.advance hs hv v).and ((ht.eventually hm).and (Ioo_mem_nhdsGT zero_lt_one))).exists
  let u := form (point v (code p,t))
  have hh : angle u∈box q := way_in hx (Ioo_subset_Icc_self ht)
  exact ⟨u,hT,hT.contact (positive_tight (hq.trans_le hh.1.1)) hg,hh,hl,way_up hx he ht.1⟩

end Chambers.Ascend.Basin.Vale
