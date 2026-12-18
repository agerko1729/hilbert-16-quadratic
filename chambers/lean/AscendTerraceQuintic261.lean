import AscendTerraceSmall261
import AscendTerraceDip261

/-! A collapsing nonattracting root at a weak quintic
provides two strict signs after any small positive
transverse step down to the trace sheet. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles (Params)
open FourCycles.Confinement (HasRay)
open Bautin (model)
variable {p : Params} {E : ℝ}

theorem FlatSheet.Mark.quintic_high (a : Mark p) (hz : Hopf.first (model p) (vertex p)=0)
    (h₅ : Focused.strength p<5) : ∃ r,0<r ∧ ∀ᶠ v in 𝓝 (Ascend.base p),
      (fit p v).field.eval (a.map v)=0 ∧ 0<(a.map v).2 ∧
      (∀ x∈Ioc 0 r, HasRay (fit p v).field (a.map v) x) ∧
      0<FourCycles.Confinement.delta (fit p v).field (a.map v) r := by
  open FourCycles.Focus.General in
  have ht := FlatSheet.focus_trace a.focus
  have hd : D4 (mode (field (model p)) (vertex p))=0 := by simpa [Hopf.first] using hz
  have hs := a.focus.second hz h₅
  have := ht.wpos
  let P := order ht (F6 _ hd) hs.ne'
  have hP : 0<P.c := mul_pos (by positivity) hs
  obtain ⟨H⟩ := ht.sectionFlow
  obtain ⟨R,hR,hg⟩ := FourCycles.Confinement.prod_radius (FourCycles.Confinement.Hopf.hasRay H ht)
  obtain ⟨r,hr,h₁⟩ := Hopf.stable_test P ht (mul_pos hP zero_lt_one) hR
  have hc : Tendsto (fun v => (model (fit p v),a.map v)) (𝓝 (Ascend.base p)) (𝓝 (model p,vertex p)) := by
    simpa only [original,a.base] using ((fit_cont p).continuousAt.prodMk a.analytic.continuousAt).tendsto
  refine ⟨r,hr.1,?_⟩
  filter_upwards [a.zero,hc.eventually h₁,((Hopf.params.tendsto _).comp hc).eventually hg,
    a.analytic.continuousAt.snd.eventually_mem (Ioi_mem_nhds (show 0<(a.map (Ascend.base p)).2 by rw [a.base];exact a.range.pos))]
      with v he hv hh hy
  have hv := hv ((evalu _ _).symm.trans he)
  simp only [mul_one,Hopf.displacement,model_field] at hv
  simp only [Function.comp_apply,FourCycles.Flow.field_coefficients,model_field] at hh
  exact ⟨he,hy,fun x hx => hh x (by rw [abs_of_pos hx.1];exact hx.2.trans_lt hr.2) he hx.1,hv⟩

def WideLast.Receding (h : WideLast p E) : Prop :=
  ∃ T,0<T ∧ ∀ᶠ n in (WideLast.tail:Filter ℕ), ∀ t∈Ioc 0 T,
    ∃ a L R, Dip (fit p (lowerE (h.v n) t)) a L R

theorem WideLast.receding_flat (h : WideLast p E) (ht : h.chart.field.trace h.src=0)
    (hz : Hopf.first (model h.chart) h.src=0) (h₅ : Focused.strength h.chart<5)
    (hc : Tendsto (fun n => (h.nests n).c) tail (𝓝 0)) : h.Receding := by
  have hv : h.src=vertex h.chart := (wide_vertex h.range h.zero h.upper ht).1
  rw [hv] at hz
  obtain ⟨a⟩ := FlatSheet.exists_mark (h.focused_of_trace ht) h.range
  obtain ⟨r,hr,hg⟩ := a.quintic_high hz h₅
  have hh := (lowerE_cont.comp (continuous_fst.snd.prodMk continuous_snd)).tendsto
    (((0:ℝ),base h.chart),(0:ℝ))
  simp only [Function.comp_apply,lowerE_zero] at hh
  obtain ⟨T,hT,hg⟩ := Motion.duration ((hh.eventually hg).and (a.small_drop h₅))
  refine ⟨T,hT,?_⟩
  have ha : Tendsto (fun n => (h.v n,h.a n)) tail (𝓝 (base h.chart,vertex h.chart)) := by
    rw [←hv];exact h.near.prodMk_nhds h.src_lim
  filter_upwards [ha.eventually a.single,(hc.prodMk_nhds h.near).eventually hg,
    hc.eventually (gt_mem_nhds hr)] with n he hg hl t ht
  have he := he (h.nests n).mid.zero
  change a.map (h.v n)=h.a n at he
  obtain ⟨⟨hz,hy,hh,hr⟩,hv⟩ := hg t ⟨ht.1.le,ht.2⟩
  have hp := (h.nests n).mid.ray.pos
  refine ⟨_,_,_,hz,hy,hl,fun x hx => hh x ⟨hp.trans_le hx.1,hx.2⟩,hv ht.1 hp ?_,hr⟩
  change FourCycles.Confinement.delta (fit p (h.v n)).field (a.map (h.v n)) _=0
  rw [he];exact sub_eq_zero.mpr (h.nests n).mid.fix

theorem WideLast.receding (h : WideLast p E) (hp : LargerSide p) (hs : h.Terrace) : h.Receding := by
  rcases hs with ⟨_,ht,⟨⟨u⟩,c,hc,⟨e,hz,h₅⟩|⟨hr,hn⟩⟩|⟨_,_,hz,h₅,⟨s⟩⟩⟩
  · exact h.receding_flat ht hz h₅ (e ▸ hc)
  · obtain ⟨L,R,hw⟩ := h.well.weak_dip (h.range.finite_fixed (h.box.pure h.range h.left)) ht hn hr u
    have hh := lowerE_cont.tendsto (base h.chart,0)
    simp only [lowerE_zero] at hh
    obtain ⟨T,hT,hg⟩ := Motion.duration (hh.eventually (hw.keep h.range))
    exact ⟨T,hT,(h.near.eventually hg).mono fun n h t ht =>
      let ⟨a,ha⟩ := h t ⟨ht.1.le,ht.2⟩
      ⟨a,L,R,ha⟩⟩
  exact h.receding_flat ht hz h₅ ((middle_zero s hp ht hz) ▸ s.cc)

end Chambers.Ascend