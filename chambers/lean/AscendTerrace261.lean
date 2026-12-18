import AscendRoofBoost261

/-! A single larger-source chamber either attaches to
an order-three unfolding, or it approaches a trace
field with one of two mutually exclusive wall events. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.WideLast
open FourCycles One.Stable Motion
open FourCycles.Focus.General (D4 mode order F4)
open Bautin (model)
open Bautin.Sky (Flight)
variable {p : Params} {E c : ℝ} {h : WideLast p E}

theorem middle_test (hp : LargerSide p) (ht : h.chart.field.trace h.src=0)
    (hm : h.LimitRoot c) (hc : Tendsto (fun n => (h.nests n).c) tail (𝓝 c)) :
    (c=0 ∧ Hopf.first (model h.chart) h.src=0) ∨
      (Cross h.chart h.src c ∧ Hopf.first (model h.chart) h.src<0) := by
  rcases hm with ⟨hm,_⟩|hm
  · left
    refine ⟨hm,?_⟩
    by_contra hn
    have htr : tr (model h.chart) h.src=0 := (trace _ _).symm.trans ht
    have hz := Chambers.Hopf.zeroTrace htr h.origin_det
    have hD : D4 (mode (field (model h.chart)) h.src)≠0 := right_ne_zero_of_mul hn
    obtain ⟨R,hR,hh⟩ := Chambers.Hopf.upper (order hz (F4 _) hD) hz h.origin_zero
    rw [hm] at hc
    have hl : Tendsto (fun n => (h.nests n).l) tail (𝓝 0) :=
      squeeze_zero (fun n => (h.nests n).low.ray.pos.le) (fun n => (h.nests n).lc.le) hc
    obtain ⟨n,h₁,h₂,h₃⟩ := ((h.lands.eventually hh).and ((contracts' htr hR hl
      (fun n => (h.nests n).low)).and (contracts' htr hR hc (fun n => (h.nests n).mid)))).exists
    have he' : vel (h.arrival n).1 (h.arrival n).2=0 := (evalu _ _).symm.trans (h.nests n).low.zero
    have hu := Set.encard_le_one_iff_subsingleton.mp (h₁ he')
    exact Last.separated (h.nests n).low (h.nests n).mid (h.nests n).lc.ne (hu h₂ h₃)
  obtain ⟨a,ha,hs,_,he⟩ := h.graph
  have hd := (physical ha hs hm.ray).1
  have ht' := hc.prodMk_nhds h.near
  have hg : ∀ᶠ n in (tail:Filter ℕ), 0<col (h.D a) rad ((h.nests n).c,h.v n) := by
    filter_upwards [he,ht'.eventually hd.eventually_analyticAt] with n he ha
    rw [←radial ha.differentiableAt,d_eq,he]
    exact ((h.nests n).larger_slopes (h.mirror n hp) (h.beta n)).2.1
  have hh := ge_of_tendsto ((col_reg hd rad).continuousAt.tendsto.comp ht') (hg.mono (fun _ h => h.le))
  rw [←radial hd.differentiableAt,d_eq,ha] at hh
  right
  refine ⟨hm,?_⟩
  by_contra! hn
  rw [(wide_vertex h.range h.zero h.upper ht).1] at hn
  exact ((h.focused_of_trace ht).falls hn hm).not_ge hh

theorem sub_septic (ht : h.chart.field.trace h.src=0) (hc : ¬h.Clear)
    (ho : ¬obstacle p) (h₁ : Hopf.first (model h.chart) h.src=0) : Focused.strength h.chart<5 := by
  have h₅ : Focused.strength h.chart≤5 := h.box.ceiling_strength h.range
  rcases h₅.lt_or_eq with h₅|h₅
  · exact h₅
  rw [(wide_vertex h.range h.zero h.upper ht).1] at h₁
  obtain ⟨c,hr,he⟩ := (h.focused_of_trace ht).restore h₁ h₅
  exfalso
  apply ho
  refine ⟨c,hr,?_,?_⟩
  · have hh := gap_form hr
    rw [he] at hh
    exact hh.symm
  apply hr.mirror
  · rw [he];exact h.box.pure h.range h.left
  rw [he];exact not_not.mp hc

def Terrace (h : WideLast p E) : Prop :=
  h.Single ∧ h.chart.field.trace h.src=0 ∧
  ((Nonempty (Flight h.chart) ∧ ∃ c, Tendsto (fun n => (h.nests n).c) tail (𝓝 c) ∧
    ((c=0 ∧ Hopf.first (model h.chart) h.src=0 ∧ Focused.strength h.chart<5) ∨
      (Cross h.chart h.src c ∧ Hopf.first (model h.chart) h.src<0))) ∨
   (¬Nonempty (Flight h.chart) ∧ Nonempty (Flight h.chart.flipped) ∧
      Hopf.first (model h.chart) h.src=0 ∧ Focused.strength h.chart<5 ∧ Nonempty h.Radii))

theorem terrace (hp : LargerSide p) (he : E<sunken p) (he' : E≤3*p.C)
    (hc : ¬h.Clear) (hs : h.Single) (ho : ¬obstacle p) :
    ∃ t : WideLast p E, t.Terrace := by
  have ht := h.single_trace hp hs he he'
  by_cases hu : Nonempty (Flight h.chart)
  · obtain ⟨φ,hφ,c,hm,hc'⟩ := h.mid_tight hp
    let t := h.subseq φ hφ
    refine ⟨t,fun n => hs _,ht,.inl ⟨hu,c,hc',?_⟩⟩
    rcases middle_test (h:=t) hp ht hm hc' with hh|hh
    · exact .inl ⟨hh.1,hh.2,sub_septic ht hc ho hh.2⟩
    exact .inr hh
  obtain ⟨s⟩ := h.roof_limits hu
  obtain ⟨u⟩ := (h.range.circuit_emits (h.box.pure h.range h.left) (not_not.mp hc)).resolve_left hu
  have hh := opposite_flat s hp hs u he ht
  exact ⟨h,hs,ht,.inr ⟨hu,⟨u⟩,hh,sub_septic ht hc ho hh,⟨s⟩⟩⟩

end Chambers.Ascend.WideLast