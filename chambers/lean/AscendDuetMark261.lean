import AscendDuetForward261

/-! At a greatest accessible bare ordinate the trace
    vanishes and the first focal quantity is nonnegative. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles One.Stable Motion
open Bautin (model)
variable {p : Params} {m : Plane} {R x : ℝ} (h : Horizon p m)
include h

theorem Horizon.step {a : Base → Plane} (ha : a (base p)=m) (ha' : ContinuousAt a (base p))
    (he : ∀ᶠ b in 𝓝 (base p), (fit p b).field.eval (a b)=0)
    (hx : x∈Ioo 0 R) (hs : Stem p m R) (hu : Free p m R) (hd : 0<D p m R) :
    ∀ᶠt in 𝓝[>] (0:ℝ),0<gapD p a (x,advance p (speed p m) t) := by
  let k := advance p (speed p m)
  have hv : Tendsto k (𝓝[>] 0) (𝓝 (base p)) := by
    simpa [k] using (advance_deriv p (speed p m)).continuousAt.tendsto.mono_left
      (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  have hm := ha'.tendsto.comp hv
  rw [ha] at hm
  filter_upwards [h.forward,hv.eventually he,(hv.prodMk_nhds hm).eventually (h.forbid hx hs hu hd)]
    with t ht he hg
  exact hg ht.1 he ht.2.1 ht.2.2 x ⟨le_rfl,hx.2⟩

theorem Horizon.sign (hx : x∈Ioo 0 R) (hs : Stem p m R) (hu : Free p m R) (hd : 0<D p m R) : 0≤D p m x := by
  obtain ⟨a,ha,ha',he⟩ := h.graph
  have hg := h.step ha ha'.continuousAt he hx hs hu hd
  have hr : AnalyticAt ℝ (gapD p a) (x,base p) := by
    apply (regular_ray (fit_reg p).contDiffAt.analyticAt ha' _ _).1
    · rw [ha];exact hs x ⟨hx.1,hx.2.le⟩
    rw [ha];exact h.zero
  have hc := (continuousAt_const (y:=x)).prodMk (advance_deriv p (speed p m)).continuousAt
  have hv := hr.continuousAt.comp_of_eq hc (by simp)
  have hh := ge_of_tendsto (hv.tendsto.mono_left nhdsWithin_le_nhds) (hg.mono (fun _ ht => ht.le))
  simpa [gapD,ha] using hh

theorem Horizon.weak : p.field.trace m=0 := by
  by_contra hn
  obtain ⟨x,hx⟩ := h.limits
  have hx := hx.resolve_left (fun e => hn e.2)
  obtain ⟨R,hr,hs,hu,hd⟩ := h.collar
  have hi : x∈Ioo 0 R := ⟨hx.ray.pos,hu x hx⟩
  have hv : IsLocalMin (D p m) x := by
    filter_upwards [Ioo_mem_nhds hi.1 hi.2] with t ht
    change D p m x≤D p m t
    rw [show D p m x=0 from sub_eq_zero.mpr hx.fix]
    exact h.sign ht hs hu hd
  obtain ⟨a,ha,ha',he⟩ := h.graph
  have hg := h.step ha ha'.continuousAt he hi hs hu hd
  have hr : AnalyticAt ℝ (gapD p a) (x,base p) := by
    apply (regular_ray (fit_reg p).contDiffAt.analyticAt ha' _ _).1
    · rw [ha];exact hx.ray
    rw [ha];exact h.zero
  have hz : col (gapD p a) rad (x,base p)=0 := by
    rw [←radial hr.differentiableAt]
    simp only [gapD,original,ha]
    exact hv.deriv_eq_zero
  have hb := Joint.positive_bias h.toLargerSide ha' (ha.symm ▸ hx) hr.differentiableAt hz
  have hq : HasDerivAt (fun t => (x,advance p (speed p m) t)) (-bias) 0 := by
    simpa [speed,hn,bias] using (hasDerivAt_const (0:ℝ) x).prodMk (advance_deriv p 0)
  have he' := hr.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hq (by simp)
  have hf : (fderiv ℝ (gapD p a) (x,base p)) (-bias)<0 := by rw [map_neg];exact neg_neg_of_pos hb
  obtain ⟨t,ht,hf⟩ := (hg.and (decrease_zero he' hf)).exists
  simp only [Function.comp_apply,advance_zero] at hf
  have hk : gapD p a (x,base p)=0 := by rw [gapD,original,ha];exact sub_eq_zero.mpr hx.fix
  rw [hk] at hf
  exact ht.not_gt hf

theorem Horizon.first : 0≤Hopf.first (model p) m := by
  by_contra! hn
  obtain ⟨R,hr,hs,hu,hd⟩ := h.collar
  obtain ⟨x,hx,hz⟩ := negative_test ((evalu _ _).symm.trans h.zero) ((trace _ _).symm.trans h.weak)
    ((determinant _ _).symm.trans_gt h.well.positive) hn hr
  exact hz.not_ge (h.sign hx hs hu hd)

end Chambers.Ascend.Duets
