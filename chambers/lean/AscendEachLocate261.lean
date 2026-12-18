import AscendEachHold261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles Confinement One.Stable Motion
open Bautin (model)
open Bautin.Sky (Pure Flight)
variable {p : Params} {x : U} {a : Base → Plane} {m : Plane} {s r : ℝ}

/-- The limiting focus and its local continuation in the three unpinned variables. -/
structure Mark (p : Params) (a : Base → Plane) : Prop extends Still p (a (base p)) where
  smooth : AnalyticAt ℝ a (base p)
  frame : ∀ᶠ v in 𝓝 (base p), Well (fit p v) (a v)

theorem Alert.mark (h : Alert x p) : ∃a,Mark p a := by
  let hw := h.close.side
  obtain ⟨m,he,hy⟩ := find_zero hw
  let w := pure_well hw h.pure he hy
  obtain ⟨a,ha,hs,hz,_⟩ := Ascend.branch (v:=base p) hw.hp.2.2.2 hy w.zero w.positive
  refine ⟨a,⟨ha.symm ▸ w,h.pure,h.project.1⟩,hs,?_⟩
  filter_upwards [continuousAt_fst.eventually_mem (Ioi_mem_nhds hw.pos),
    (fit_cont p).continuousAt.eventually (Shelf.pure_near h.pure hw.infinity),
    hz,hs.continuousAt.snd.eventually_mem (Ioi_mem_nhds (ha.symm ▸ hy))] with v hv hp he hy
  exact pure_well (larger_fit hw hv) hp he hy

def unitAt (p : Params) (m : Plane) (r : ℝ) := Cross p m r ∧ deriv (D p m) r=0

theorem Mark.reg (k : Mark p a) (h : Cross p (a (base p)) r) :
    AnalyticAt ℝ (gapD p a) (r,base p) :=
  (regular_ray (fit_reg p).contDiffAt.analyticAt k.smooth h.ray h.zero).1

theorem Mark.limit (k : Mark p a) {ι : Type*} {l : Ultrafilter ι}
    {v : ι → Base} {s : ι → ℝ} (hv : Tendsto v l (𝓝 (base p)))
    (hs : ∀ᶠi in (l : Filter ι),unitAt (fit p (v i)) (a (v i)) (s i)) :
    ∃ r,Tendsto s l (𝓝 r) ∧
      ((r=0 ∧ p.field.trace (a (base p))=0) ∨ unitAt p (a (base p)) r) := by
  obtain ⟨r,ht,hk⟩ := k.toStill.limit ((fit_cont p).continuousAt.tendsto.comp hv)
    (k.smooth.continuousAt.tendsto.comp hv) (hs.mono fun _ h=>h.1)
  rcases hk with he|he
  · exact ⟨r,ht,.inl he⟩
  let H := k.reg he
  have hu := ht.prodMk_nhds hv
  have hd : col (gapD p a) rad (r,base p)=0 := by
    apply tendsto_nhds_unique ((col_reg H rad).continuousAt.tendsto.comp hu)
    apply tendsto_const_nhds.congr'
    filter_upwards [hu.eventually H.eventually_analyticAt,hs] with i hi hs
    change 0=col (gapD p a) rad (s i,v i)
    rw [←radial hi.differentiableAt]
    exact hs.2.symm
  rw [←radial H.differentiableAt] at hd
  exact ⟨r,ht,.inr ⟨he,hd⟩⟩

theorem Mark.guard {E : Type*} [TopologicalSpace E] {o : E} {g : E → Base}
    {P : E → Prop} (k : Mark p a) (hg : Tendsto g (𝓝 o) (𝓝 (base p)))
    (shield : ∀r,(r=0 ∧ p.field.trace (a (base p))=0) ∨ unitAt p (a (base p)) r →
      ∀ᶠz in 𝓝 (o,r),P z.1 → ¬unitAt (fit p (g z.1)) (a (g z.1)) z.2) :
    ∀ᶠz in 𝓝 o,P z → ¬Danger (fit p (g z)) := by
  apply Filter.mem_iff_ultrafilter.mpr
  intro l hl
  by_contra hn
  change ¬∀ᶠz in (l:Filter E),P z → ¬Danger (fit p (g z)) at hn
  have hh := Ultrafilter.eventually_not.mpr hn
  push Not at hh
  have hv := hg.mono_left hl
  have hq : ∀ᶠz in (l:Filter E),∃r,unitAt (fit p (g z)) (a (g z)) r := by
    filter_upwards [hh,hv.eventually k.frame] with z hz hw
    obtain ⟨m,s,_,hr,hs⟩ := hz.2
    exact ⟨s,hw.unique m hr.pos hr.zero ▸ (show unitAt _ m s from ⟨hr,hs⟩)⟩
  obtain ⟨r,hr⟩ := hq.choice
  obtain ⟨b,hb,ht⟩ := k.limit hv hr
  obtain ⟨z,hz,hu,hx⟩ := (hh.and (hr.and (((tendsto_id.mono_left hl).prodMk_nhds hb).eventually (shield b ht)))).exists
  exact hx hz.1 hu

theorem Alert.positive (h : Alert x p) (k : Mark p a) (ht : 0<p.R p.A) :
    ∃r,unitAt p (a (base p)) r := by
  by_contra! hn
  have he := heated k.toWell ((height_eq k.region.hp).symm.trans_gt ht)
  have hh := k.guard (P:=fun _=>True) tendsto_id
    (fun r hr => (hr.elim (fun e=>he.ne' e.2) (hn r)).elim)
  obtain ⟨_,hv,hw⟩ := mem_closure_iff_nhds.mp h _ hh
  exact hv trivial hw.2

theorem Alert.deep (h : Alert x p) : 0<depth p := by
  let hw := h.close.side
  obtain ⟨a,k⟩ := h.mark
  apply div_pos _ (neg_pos.mpr hw.theta)
  rcases h.close.top.eq_or_lt with he|he
  · rw [slack_eq hw,show p.α=0 by simp [Params.α,←he],zero_add]
    exact h.box.choose_spec.beta
  obtain ⟨r,h₁,h₂⟩ := h.positive k he
  exact (show Alarm p _ r from ⟨h.close.band,h.close.plank,(k.toWell.sign_R hw.pos).1.mp he,h₁,h₂.ge⟩).bounds.1

theorem Alert.flat (h : Alert x p) (k : Mark p a) (he : p.R p.A=0) :
    a (base p)=vertex p ∧ Focused p := by
  let hw := h.close.side
  have ha := k.toWell.unique_R hw.pos he
  have ht : p.field.trace (a (base p))=0 := by
    rw [Params.mark_trace hw.hp k.upper k.zero,Params.h,←ha,sub_self,zero_mul,zero_div]
  obtain ⟨hm,hz⟩ := wide_vertex hw k.zero k.upper ht
  exact ⟨hm,⟨hw.hp,hw.left,left_k hw,hz,hw.theta,h.box.choose_spec.beta⟩,hm ▸ k.positive⟩

end Chambers.Ascend.Duets.OneEach
