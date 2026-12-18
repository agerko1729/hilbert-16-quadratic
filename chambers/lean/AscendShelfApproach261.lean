import AscendShelfClear261

/-! Full coefficient sequences and the selected mark at
a limit of saturated chambers on the trace sheet. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Shelf
open FourCycles (Params)
open Bautin (model)
variable {x : U} {v : Site}

theorem mark_seq {q : ℕ → Site} {a : ℕ → Plane} (hv : Tendsto q atTop (𝓝 v))
    (hq : LargerSide (form v)) (he : ∀ n, (form (q n)).field.eval (a n)=0) :
    ∃ m : Plane, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (a ∘ φ) atTop (𝓝 m) := by
  have hh := hq.infinity
  have hf : LeadingRegular (model (form v)) := by
    intro x hx he
    exact hh ⟨x,hx,by simp [ang,he],.inl he⟩
  obtain ⟨R,_,hR⟩ := Zeros.uniform_bound hf
  have hd := ((works (v:=v) hq.left).tendsto.comp hv).eventually hR
  have hb : ∀ᶠ n in atTop, a n∈Metric.closedBall 0 R := by
    filter_upwards [hd] with n hn
    apply hn
    exact (evalu _ _).symm.trans (he n)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hb
  let k (n : ℕ) := n+N
  have hk : StrictMono k := fun i j hij => Nat.add_lt_add_right hij N
  have hs (n : ℕ) : (a ∘ k) n∈Metric.closedBall 0 R := hN (k n) (Nat.le_add_left _ _)
  obtain ⟨x,_,φ,hφ,hl⟩ := (isCompact_closedBall (0:Plane) R).tendsto_subseq hs
  exact ⟨x,k ∘ φ,hk.comp hφ,hl⟩

structure Approach (x : U) (v : Site) where
  frame : Frame (form v)
  height : height (form v) (base (form v))=0
  z : ℕ → Site
  a : ℕ → Plane
  fields : Tendsto z atTop (𝓝 v)
  marks : Tendsto a atTop (𝓝 (vertex (form v)))
  members : ∀ n,z n∈nearChamber x
  nests : ∀ n,Stack (form (z n)) (a n)

theorem Touch.approach (h : Touch x v) (hp : LargerSide (form v)) (hh : v.2.2.2=0) :
    Nonempty (Approach x v) := by
  have ht := (height_form v).trans hh
  have hF := h.frame hp
  obtain ⟨z,hz,hs⟩ := mem_closure_iff_seq_limit.mp h
  choose a ha using fun n => (hz n).1.2.2.2
  let s (n : ℕ) := (ha n).some
  obtain ⟨m,φ,hφ,hm⟩ := mark_seq hs hp (fun n => (s n).low.zero)
  have hv := hs.comp hφ.tendsto_atTop
  have hne := (((works (v:=v) hp.left).tendsto.comp hv).prodMk_nhds hm)
  have hc : Continuous (fun z : Coeff × Plane => vel z.1 z.2) := by unfold vel hom;fun_prop
  have he : (form v).field.eval m=0 := by
    rw [evalu]
    apply tendsto_nhds_unique (hc.continuousAt.tendsto.comp hne)
    exact tendsto_const_nhds.congr' (Eventually.of_forall (fun n => ((evalu _ _).symm.trans (s (φ n)).low.zero).symm))
  have hw : (form v).A≤m.2 := le_of_tendsto_of_tendsto hv.snd_nhds.fst_nhds hm.snd_nhds
    (Eventually.of_forall (fun n => ((s (φ n)).larger_mark (hz (φ n)).1.1).le))
  rw [hF.clear ht m (hp.pos.trans_le hw) hw he] at hm
  exact ⟨⟨hF,ht,_,_,hv,hm,fun n => hz _,fun n => s _⟩⟩

namespace Approach
variable (h : Approach x v)
abbrev chart (_h : Approach x v) := form v
abbrev src := vertex h.chart
theorem range : LargerSide h.chart := h.frame.side
theorem focused : Focused h.chart := h.frame.focused h.height
theorem origin_det : 0<det (model h.chart) h.src := (determinant _ _).symm.trans_gt h.focused.positive
theorem origin_zero : vel (model h.chart) h.src=0 := (evalu _ _).symm.trans h.focused.zero
theorem origin_trace : tr (model h.chart) h.src=0 := (trace _ _).symm.trans h.focused.weak
def arrival (n : ℕ) := (model (form (h.z n)),h.a n)
theorem lands : Tendsto h.arrival atTop (𝓝 (model h.chart,h.src)) :=
  ((works (v:=v) h.range.left).tendsto.comp h.fields).prodMk_nhds h.marks

end Approach
end Chambers.Ascend.Shelf