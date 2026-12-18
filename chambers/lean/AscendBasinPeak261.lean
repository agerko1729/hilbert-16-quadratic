import AscendBasinBounds261

/-! A minimizing stack sequence has a marked limit of positive
determinant even in the presence of another finite collision. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles
open Bautin (model)
variable {p : Params} {m : Plane} {E : ℝ}

structure Peak (p : Params) (E : ℝ) where
  u : Base
  src : Plane
  initial : u.1≤p.A
  barrier : E≤u.2.1
  range : Area (fit p u)
  least : ∀ v∈hill p E,u.1≤v.1
  v : ℕ → Base
  a : ℕ → Plane
  fields : Tendsto v atTop (𝓝 u)
  marks : Tendsto a atTop (𝓝 src)
  members : ∀ n,v n∈hill p E
  nests : ∀ n, Stack (fit p (v n)) (a n)
  sink : ∀ n,(fit p (v n)).field.trace (a n)<0

theorem minimize (h : SinkSide p) (s : Stack p m) (ht : p.field.trace m<0) (hf : model p∈U)
    (he : E≤p.e) : Nonempty (Peak p E) := by
  have ha := area h s
  have hh : base p∈hill p E := ⟨le_rfl,he,JoinedIn.refl hf,ha,m,ht,⟨s⟩⟩
  obtain ⟨u,hu,hmin⟩ := (compact_hill p E).exists_isMinOn ⟨base p,subset_closure hh⟩ continuous_fst.continuousOn
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp hu
  have hw := Area.survives ha.toIndex ht (fun n => (hv n).2.2.2.1)
  have he' : E≤u.2.1 := ge_of_tendsto ht.snd_nhds.fst_nhds (Eventually.of_forall (fun n => (hv n).2.1))
  choose a hl hs using fun n => (hv n).2.2.2.2
  let w (n : ℕ) := (hs n).some
  obtain ⟨z,φ,hφ,hz⟩ := mark_subseq ht hw.infinity (fun n => (w n).low.zero)
  exact ⟨⟨u,z,hmin (subset_closure hh),he',hw,fun _ hr => hmin (subset_closure hr),v ∘ φ,a ∘ φ,
    ht.comp hφ.tendsto_atTop,hz,fun n => hv (φ n),fun n => w (φ n),fun n => hl (φ n)⟩⟩

theorem Area.at_vertex (h : Area p) (he : p.field.eval m=0) (hy : 0<m.2)
    (ht : p.field.trace m=0) : m=vertex p ∧ Mark p := by
  obtain ⟨_,hx,hR,_,hh⟩ := axis_zero h he
  rw [hh,Params.h,div_eq_zero_iff,mul_eq_zero] at ht
  have ha := sub_eq_zero.mp ((ht.resolve_right hy.ne').resolve_right (add_pos zero_lt_one hy).ne')
  rw [ha] at hx hR
  have hw : Mark p := ⟨h,by simp [Params.α,hR]⟩
  exact ⟨Prod.ext (hx.trans hw.anchor) ha,hw⟩

namespace Peak
variable (h : Peak p E)
def chart := fit p h.u
def tail : Ultrafilter ℕ := Ultrafilter.of atTop
theorem tail_le : (tail:Filter ℕ)≤atTop := Ultrafilter.of_le _
theorem near : Tendsto h.v tail (𝓝 h.u) := h.fields.mono_left tail_le
theorem src_lim : Tendsto h.a tail (𝓝 h.src) := h.marks.mono_left tail_le
theorem lands : Tendsto (fun n => (model (fit p (h.v n)),h.a n)) atTop (𝓝 (model h.chart,h.src)) :=
  ((fit_cont p).continuousAt.tendsto.comp h.fields).prodMk_nhds h.marks
theorem zero : h.chart.field.eval h.src=0 := by
  have ev : Continuous (fun z : Base × Plane => (fit p z.1).field.eval z.2) := by
    simp only [fit,Params.field,Field.eval,Poly.eval];fun_prop
  apply tendsto_nhds_unique (ev.continuousAt.tendsto.comp (h.fields.prodMk_nhds h.marks))
  exact tendsto_const_nhds.congr' (Eventually.of_forall (fun n => (h.nests n).low.zero.symm))

theorem upper : 0<h.src.2 :=
  lt_of_le_of_ne (ge_of_tendsto h.marks.snd_nhds (Eventually.of_forall (fun n => (h.nests n).low.pos.le)))
    (axis_zero h.range h.zero).1.symm

theorem tr_le : h.chart.field.trace h.src≤0 := by
  rw [trace]
  exact le_of_tendsto (Zeros.tr_continuous.continuousAt.tendsto.comp h.lands)
    (Eventually.of_forall (fun n => by simpa [←trace] using (h.sink n).le))

theorem positive : 0<h.chart.field.det h.src := by
  by_cases he : h.chart.field.trace h.src=0
  · obtain ⟨hm,hu⟩ := h.range.at_vertex h.zero h.upper he
    rw [hm];exact hu.positive
  have ht := Zeros.tr_continuous.continuousAt.tendsto.comp h.lands
  have hd := Zeros.det_continuous.continuousAt.tendsto.comp h.lands
  have hb : (tr (model h.chart) h.src)^2≤4*det (model h.chart) h.src :=
    le_of_tendsto_of_tendsto (ht.pow 2) (hd.const_mul 4)
      (Eventually.of_forall (fun n => by
        simp only [Function.comp_apply,←field_trace,←field_det,model_field]
        exact (h.nests n).good.2.le))
  rw [←field_trace,←field_det,model_field] at hb
  linarith only [hb,sq_pos_of_ne_zero he]

theorem graph : ∃ a : Base → Plane, a h.u=h.src ∧ AnalyticAt ℝ a h.u ∧
    (∀ᶠ u in 𝓝 h.u, (fit p u).field.eval (a u)=0) ∧
    (∀ᶠ n in (tail:Filter ℕ), a (h.v n)=h.a n) := by
  obtain ⟨a,h₀,ha,he,hh⟩ := branch (p:=p) h.range.bank.ne' h.upper h.zero h.positive
  refine ⟨a,h₀,ha,he,?_⟩
  filter_upwards [(h.near.prodMk_nhds h.src_lim).eventually hh] with n hn
  exact hn (h.nests n).low.zero

end Peak
end Chambers.Ascend.Basin
