import AscendEachHigh261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles Confinement One.Stable Motion
open Bautin (model)
open Bautin.Sky (Pure Flight)
variable {p : Params} {x : U} {a : Base → Plane} {m : Plane} {s r : ℝ}

namespace Glow
open FlatSheet.Mark (pivot)
variable (b : FlatSheet.Mark p) (H : Signed (field (model p)) (vertex p)) {d : Base}

theorem at_zero (d : Base) : col (b.scaled H) (0,d) (pivot p)=C b H (pivot p)*buoy p d := by
  let f : ℝ → Point := fun t:ℝ=>(0,L d (base p,t))
  have hz : f 0=pivot p := by simp [f,pivot]
  have hv : HasDerivAt f (0,d) 0 := (hasDerivAt_const 0 _).prodMk (L_rate _ _ 0)
  have he := (b.scaled_smooth H).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hv hz.symm
  have hh : (b.scaled H ∘ f) =ᶠ[𝓝 0] (fun t=>C b H (f t)*height p (L d (base p,t))) := by
    have hk := formula b H
    rw [←hz] at hk
    filter_upwards [hv.continuousAt.eventually hk] with t ht
    simpa [Z,f] using ht
  have hc := ((C_reg b H).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hv hz.symm
  have hy := (hc.fun_mul (buoy_rate (L_rate d (base p) 0) (L₀ _ _))).congr_of_eventuallyEq hh
  have ht : height p (base p)=0 := by unfold height base;rw [b.focus.ceiling_eq,sub_self]
  have h := he.unique hy
  simpa only [Function.comp_apply,hz,L₀,ht,mul_zero,zero_add,col] using h

theorem minimal_guard (h : Minimal x p) {E : Type*} [TopologicalSpace E] {o : E} {g : E → Base}
    {P : E → Prop} (hg : Tendsto g (𝓝 o) (𝓝 (base p)))
    (hu : ∀ᶠz in 𝓝 (o,(0:ℝ)),P z.1 → ¬unitAt (fit p (g z.1)) (b.map (g z.1)) z.2) :
    ∀ᶠz in 𝓝 o,P z → ¬Danger (fit p (g z)) := by
  apply (bridge b h.alert).guard hg
  rintro r (⟨rfl,_⟩|hr)
  · exact hu
  exact ((back_guard h.alert (bridge b h.alert) h.cold hr).1.ne h.high).elim

def track (x : U) (p : Params) (a : Base→Plane) : Set Point :=
  {z | z.2∈slice x p ∧ Cross (fit p z.2) (a z.2) z.1}

theorem far (h : Minimal x p) (hn : pivot p∉closure (track x p b.map)) :
    ∀ᶠ w in 𝓝 (pivot p),0<w.1 → w.2∈slice x p → 0<b.scaled H w := by
  let k := bridge b h.alert
  obtain ⟨I,hI,V,hV,he⟩ := mem_nhds_prod_iff.mp (isClosed_closure.isOpen_compl.mem_nhds hn)
  obtain ⟨l,u,hh,hb⟩ := mem_nhds_iff_exists_Ioo_subset.mp hI
  filter_upwards [physical b H,continuousAt_snd.eventually hV,
    (show Tendsto Prod.snd (𝓝 (pivot p)) (𝓝 (base p)) from continuousAt_snd).eventually k.frame,
    continuousAt_fst.eventually_mem (Iio_mem_nhds hh.2)] with z hz hv hw hy ht hi
  obtain ⟨m,_,s,hs,_⟩ := hi.1.descends
  have hm := hw.unique m hs.pos hs.zero
  subst m
  have hle : u≤s := by
    by_contra! h'
    exact he (show (s,z.2)∈ I ×ˢ V from ⟨hb ⟨hh.1.trans hs.ray.pos,h'⟩,hv⟩)
      (subset_closure (show (s,z.2)∈track x p b.map from ⟨hi,hs⟩))
  by_contra! h'
  have h₀ : gapD p b.map z≤0 := by rw [(hz ht).2];exact mul_nonpos_of_nonneg_of_nonpos ht.le h'
  have hret := disk_return hs.periodic hs.surrounds hs.zero (horiz _) hs.ray.pos hs.launch_mem
  exact (hi.1.sign hw.zero hw.upper (hy.trans_le hle)
    (fun y hy=>hret y ⟨ht.trans_le hy.1,hy.2⟩) h₀).ne (sub_eq_zero.mpr hs.fix)

theorem approaches (h : Minimal x p) : pivot p∈closure (track x p b.map) := by
  by_contra hn
  let d := coast (p.A/2)
  have hg := move_down h.alert (half_pos b.range.pos) (.inr (half_lt_self b.range.pos))
  apply h.launch h.alert.close (fun _ h=>h) hg
  change Shield p (slice x p) d
  have hk := bridge b h.alert
  apply Eventually.self_of_nhds
  apply hk.tilt
  rintro r (⟨rfl,_⟩|hh)
  swap
  · exact ((back_guard h.alert hk h.cold hh).1.ne h.high).elim
  let o := ((d,(base p,(0:ℝ))),(0:ℝ))
  have hp : ContinuousAt guidePoint o := by unfold guidePoint L;fun_prop
  have hm : Tendsto guidePoint (𝓝 o) (𝓝 (pivot p)) := by simpa only [guidePoint,o,L₀,pivot] using hp.tendsto
  have hb : ContinuousAt (fun z : (Base × (Base × ℝ)) × ℝ=>(z.2,z.1.2.1)) o := by fun_prop
  obtain ⟨H⟩ := (FlatSheet.focus_trace b.focus).sectionFlow
  have hd : col (-(b.scaled H)) (0,d) (pivot p)<0 := by
    rw [col,(b.scaled_smooth H).differentiableAt.hasFDerivAt.neg.fderiv]
    apply neg_neg_of_pos
    change 0<col (b.scaled H) (0,d) (pivot p)
    rw [at_zero]
    exact mul_pos (positive b H) (hg.heat.resolve_left (by rw [h.cold];exact lt_irrefl _))
  filter_upwards [hm.eventually (test b H),hb.eventually (far b H h hn),
    response (b.scaled_smooth H).neg hd] with z hz hb hh hi ht hu
  have h₀ := (hz.root hu.1).1
  have hs := (hb hu.1.ray.pos hi).trans (neg_lt_neg_iff.mp (hh ht))
  rw [hz.scaled,h₀,mul_zero] at hs
  exact hs.false
end Glow

end Chambers.Ascend.Duets.OneEach
