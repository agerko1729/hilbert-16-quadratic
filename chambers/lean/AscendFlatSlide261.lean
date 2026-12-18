import AscendFlatDrop261
import AscendFlatCollar261
import AscendFlatOuter261

/-! The shear turns a stack at a positive small middle
radius into another stack, uniformly near a quintic.
The shifted weak quintic turns into a cubic with a uniform
one-sided collar. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.FlatSheet.Mark
open FourCycles (Params)
open FourCycles.Confinement (delta)
open Bautin (model)
variable {p : Params} {X R : ℝ}
variable (a : Mark p) (s : Span p (vertex p) X R)
    (h₅ : Focused.strength p<5) (hz : Hopf.first (model p) (vertex p)=0)
include a s

theorem shell : ∀ᶠ v in 𝓝 (Ascend.base p), LargerSide (fit p v) ∧ 0≤(fit p v).β ∧
    (fit p v).field.eval (a.map v)=0 ∧ 0<(a.map v).2 ∧ Span (fit p v) (a.map v) X R := by
  have hA : 0<(Ascend.base p).1 := a.range.pos
  have hy : 0<(a.map (Ascend.base p)).2 := by rw [a.base];exact a.range.pos
  have hv : Span (fit p (Ascend.base p)) (a.map (Ascend.base p)) X R := by simpa [a.base]
  filter_upwards [continuousAt_fst.eventually_mem (Ioi_mem_nhds hA),
    (beta_cont p (Ascend.base p) hA).eventually_mem (Ioi_mem_nhds a.focus.amplitude),
    a.zero,a.analytic.continuousAt.snd.eventually_mem (Ioi_mem_nhds hy),
    hv.keep a.analytic a.zero.self_of_nhds] with v hA hb hz hy hs
  exact ⟨larger_fit a.range hA,hb.le,hz,hy,hs⟩

include hz h₅ in
theorem move : ∀ᶠ z in 𝓝 (((0:ℝ),Ascend.base p),(0:ℝ)), 0<z.2 → 0<z.1.1 →
    0<height p z.1.2 → FourCycles.Confinement.delta (fit p z.1.2).field (a.map z.1.2) z.1.1=0 →
    Full p (slide z.1.2 z.2) := by
  have hv : Tendsto (fun z : Point × ℝ => slide z.1.2 z.2)
      (𝓝 ((0,Ascend.base p),0)) (𝓝 (Ascend.base p)) := by
    simpa only [Function.comp_def,slide_zero] using (slide_cont.comp (continuous_fst.snd.prodMk continuous_snd)).tendsto
      (((0:ℝ),Ascend.base p),(0:ℝ))
  have hl := (s.ray X ⟨le_rfl,s.lt.le⟩).pos
  filter_upwards [hv.eventually (a.shell s),continuousAt_fst.fst.eventually_mem (Iio_mem_nhds hl),
    a.interior h₅ hz] with z hv hx hh ht hr hm hδ
  obtain ⟨hp,hb,h0,hy,hs⟩ := hv
  refine ⟨hb,_,hs.light hp h0 hy ⟨hr,hx⟩ (hh ht hr hδ) ?_⟩
  change 0<height p (slide z.1.2 z.2)
  rwa [slide_margin]

include hz in
theorem finish : ∀ᶠ t in 𝓝 (0:ℝ), 0<t →
    ∀ᶠ v in 𝓝 (slide (Ascend.base p) t), 0<height p v → Full p v := by
  have ht : Tendsto (line (axis p)) (𝓝 0) (𝓝 (axis p)) := by
    simpa using (show Continuous (line (axis p)) by unfold line;fun_prop).tendsto 0
  have hs : Tendsto (slide (Ascend.base p)) (𝓝 0) (𝓝 (Ascend.base p)) := by
    simpa using (show Continuous (slide (Ascend.base p)) by unfold slide;fun_prop).tendsto 0
  have hk : 0<p.q*p.A-p.k := by
    have hl := a.focus.low hz
    rw [Focused.u,div_lt_iff₀ (add_pos zero_lt_one a.range.pos)] at hl
    unfold Params.k
    linarith only [hl]
  filter_upwards [hs.eventually (a.shell s),ht.eventually a.sheet_mark] with t hs hm ht
  rw [slide_sheet p t a.focus] at hs ⊢
  rw [hm.2] at hs
  let r := sheet p (line (axis p) t)
  have hh : Hopf.first (model r) (vertex r)<0 := by
    have h₁ := hm.1.first
    rw [score_line a.focus hz t] at h₁
    exact neg_of_mul_neg_right (h₁.trans_lt (mul_neg_of_pos_of_neg a.range.pos
      (mul_neg_of_neg_of_pos (neg_neg_of_pos hk) ht))) (pow_nonneg hm.1.pos.le _)
  exact hs.2.2.2.2.collar hs.1 hm.1 hh

end Chambers.Ascend.FlatSheet.Mark