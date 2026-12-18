import AscendDuetGate261

/-! The whole negative-height collar of a strict weak pulse
    consists of regular paired sinks. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open Bautin (model)
open Shelf (Site code)
abbrev param := Shelf.form
variable {p : Params} {m : Plane} {v : Site} {b : FourCycles.Positive.Profile}

structure Ready (p : Params) : Prop where
  bed : ∃b,Banks p b (vertex p)
  focus : Focused p
  carry : Carry p
  pulse : Pulse p (vertex p)

def Both (p : Params) := PairedAt p ∧ Carry p
theorem Both.live (h : Both p) : model p∈U := h.1.choose_spec.live h.2
theorem Both.region (h : Both p) : LargerSide p := h.1.choose_spec.well.region
theorem Both.negative (h : Both p) : p.R p.A<0 := by
  obtain ⟨m,b,hm,hc,_⟩ := h.1
  rw [(Fence.Two.levels hm.cold.repr).1]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg b.u_pos (hm.shift hc)) (add_pos h.region.pos b.S_pos)

theorem weak_ready (h : Banks p b m) (hv : p.R p.A=0) (hc : Carry p) (hp : Pulse p m) : Ready p := by
  obtain ⟨rfl,hf⟩ := h.focus hv
  exact ⟨⟨_,h⟩,hf,hc,hp⟩

theorem Pulse.of_span {x R : ℝ} (he : p.field.eval m=0) (hy : 0<m.2) (hx : x∈Ioo 0 R)
    (hs : Span p m x R) (hp : 0<D p m x) (hn : D p m R<0) : Pulse p m := by
  obtain ⟨r,hr,h₁⟩ := intermediate_value_Ioo' hx.2.le (span_cont he hs) ⟨hn,hp⟩
  have ha : Cross p m r := ⟨he,hy,hs _ (Ioo_subset_Icc_self hr),sub_eq_zero.mp h₁⟩
  obtain ⟨T,ht,hT⟩ := longer ha
  refine ⟨R,?_,hn,x,hx,hp⟩
  intro y hy
  rcases le_total y x with hu|hu
  · exact hT _ ⟨hy.1,hu.trans (hr.1.trans ht).le⟩
  exact hs _ ⟨hu,hy.2⟩

theorem Pulse.near {a : Site → Plane} (hq : 0<v.1.1) (ha : AnalyticAt ℝ a v)
    (h : Pulse (param v) (a v)) (he : (param v).field.eval (a v)=0) :
    ∀ᶠ w in 𝓝 v,(param w).field.eval (a w)=0 → 0<(a w).2 → Pulse (param w) (a w) := by
  obtain ⟨R,hs,hn,x,hx,hp⟩ := h
  filter_upwards [Shelf.fixed_band hq ha (hs.part hx.1) he,
    (Shelf.fixed_ray hq ha (hs x (Ioo_subset_Ioc_self hx)) he).eventually_mem (Ioi_mem_nhds hp),
    (Shelf.fixed_ray hq ha (hs R ⟨hx.1.trans hx.2,le_rfl⟩) he).eventually_mem (Iio_mem_nhds hn)]
    with w hw hi hj he hy
  exact of_span he hy hx hw hi hj

theorem mirror_cont (hw : LargerSide (param v)) : ContinuousAt (fun z : Site=>model (param z).flipped) v := by
  have hq : 0<v.1.1 := hw.left
  have ha : 0<v.2.1 := hw.pos
  simp only [model,Params.flipped,param,Shelf.form]
  fun_prop (disch:=positivity)

theorem corner_cont (hw : LargerSide (param v)) :
    ContinuousAt (fun z : Site=>FourCycles.Positive.correction (param z) 0) v := by
  have hq : 0<v.1.1 := hw.left
  have hk : 0<1-v.1.1 := sub_pos.mpr hw.right
  have ha : 0<v.2.1 := hw.pos
  simp only [FourCycles.Positive.correction,Params.θ,Params.β,Params.α,Params.R,Params.xNull,Params.k,param,Shelf.form]
  fun_prop (disch:=positivity)

theorem Banks.near (h : Banks (param v) b m) (hc : Carry (param v)) :
    ∀ᶠ w in 𝓝 v,w.2.2.2≤0 → ∃t a,Banks (param w) t a ∧ Carry (param w) := by
  have hw := h.region
  have hq : 0<v.1.1 := hw.left
  filter_upwards [Shelf.valid hw h.cold.beta,(Shelf.works hq).eventually (Shelf.pure_near h.pure hw.infinity),
    h.cold.keep hc (mirror_cont hw),(corner_cont hw).eventually_mem (Iio_mem_nhds h.cold.corner)] with w hv hp hcarry hk hh
  have he : (param w).R (param w).A≤0 := ((height_eq hv.1.hp).trans (Shelf.height_form w)).trans_le hh
  obtain ⟨b,hb⟩ := Duets.cold hv.1 he hv.2 hk
  obtain ⟨m,hm,hy⟩ := find_zero hv.1
  let h := pure_well hv.1 hp hm hy
  exact ⟨b,m,hb.banks h (below_trace h he) hp hcarry,hcarry⟩

theorem Ready.opened (h : Ready (param v)) :
    ∀ᶠw in 𝓝 v,(w.2.2.2=0 → Ready (param w)) ∧ (w.2.2.2<0 → Both (param w)) := by
  obtain ⟨b,hb⟩ := h.bed
  have hq : 0<v.1.1 := hb.region.left
  obtain ⟨a,he,hs,hv,_⟩ := Shelf.branch hq hb.upper hb.zero hb.positive
  have ht : Pulse (param v) (a v) := he.symm ▸ h.pulse
  filter_upwards [hb.near h.carry,hv,ht.near hq hs (he.symm ▸ hb.zero),
    hs.continuousAt.snd.eventually_mem (Ioi_mem_nhds (he.symm ▸ hb.upper))] with w hw hz hp hy
  by_cases h₀ : w.2.2.2≤0
  swap
  · exact ⟨fun h=>(h₀ h.le).elim,fun h=>(h₀ h.le).elim⟩
  obtain ⟨b,m,hb,hc⟩ := hw h₀
  have hd : (param w).R (param w).A=w.2.2.2 := (height_eq hb.region.hp).trans (Shelf.height_form w)
  have hh := hp hz hy
  rw [hb.unique _ hy hz] at hh
  refine ⟨fun h=>weak_ready hb (hd.trans h) hc hh,?_⟩
  intro ht
  have he : 0<(param w).α := div_pos (neg_pos.mpr (hd.trans_lt ht)) (add_pos zero_lt_one hb.region.pos)
  exact ⟨⟨m,b,hb,hb.cool he,hh.pair hb.zero hb.upper (hb.cool he)⟩,hc⟩

end Chambers.Ascend.Duets
