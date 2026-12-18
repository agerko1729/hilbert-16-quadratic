import AscendWideRay261
import AscendSheet261

/-! The three limiting section radii are simultaneous. A zero
radius is possible only at a weak mark. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open Bautin (model)
variable {p : Params} {E : ℝ}

namespace WideLast
variable (h : WideLast p E)

def chart := fit p h.u
def tail : Ultrafilter ℕ := Ultrafilter.of atTop
theorem tail_le : (tail:Filter ℕ)≤atTop := Ultrafilter.of_le _
theorem near : Tendsto h.v tail (𝓝 h.u) := h.fields.mono_left tail_le
theorem src_lim : Tendsto h.a tail (𝓝 h.src) := h.marks.mono_left tail_le
theorem mirror (n : ℕ) (hp : LargerSide p) : LargerSide (fit p (h.v n)) :=
  larger_fit hp (hp.pos.trans_le (h.members n).1)

def LimitRoot (r : ℝ) := (r=0 ∧ h.chart.field.trace h.src=0) ∨ Cross h.chart h.src r
theorem beta (n : ℕ) : 0≤(fit p (h.v n)).β := (h.members n).2.2.2.1

def Clear : Prop := ¬circuit (model h.chart)
theorem clear_zone (hc : h.Clear) :
    ∀ᶠ u in 𝓝 h.u, ¬circuit (model (fit p u)) ∧ 0≤(fit p u).β := by
  have hs : SimpleZeros (model h.chart) := fun x hx => (h.box.pure h.range h.left _ hx).ne'
  have hv := Limit.simple_no_circuit hs h.range.infinity hc
  filter_upwards [(fit_cont p).continuousAt.eventually hv,
    (beta_cont p h.u h.range.pos).eventually_mem (Ioi_mem_nhds h.box.beta)] with u hu hg
  exact ⟨hu,hg.le⟩

theorem clear_space (hc : h.Clear) :
    ∀ᶠ z in 𝓝 (model h.chart,h.src), ∀ u, model (fit p u)=z.1 →
      ¬circuit (model (fit p u)) ∧ 0≤(fit p u).β := by
  let b (f : Coeff) : Base := (1-f 1,f 2,f 0)
  have hb : Continuous b := by unfold b;fun_prop
  have hi (u : Base) : b (model (fit p u))=u := by simp [model,b,fit]
  have hh : Tendsto (fun z : Coeff × Plane => b z.1) (𝓝 (model h.chart,h.src)) (𝓝 h.u) := by
    have ht := (hb.comp continuous_fst).tendsto (model h.chart,h.src)
    simpa [Function.comp_def,chart,hi] using ht
  filter_upwards [hh.eventually (h.clear_zone hc)] with z hz u hu
  rwa [←hu,hi] at hz

theorem pick (hc : h.Clear) (v : ℕ → ℝ) (hv : ∀ n,Cross (fit p (h.v n)) (h.a n) (v n)) :
    ∃ r, Tendsto v tail (𝓝 r) ∧ h.LimitRoot r :=
  wide_limit_ray ((fit_cont p).continuousAt.tendsto.comp h.near) h.src_lim h.box h.range h.left h.zero h.above hc hv

structure Radii where
  l : ℝ
  c : ℝ
  r : ℝ
  lc : l≤c
  cr : c≤r
  low : h.LimitRoot l
  mid : h.LimitRoot c
  high : h.LimitRoot r
  ll : Tendsto (fun n => (h.nests n).l) tail (𝓝 l)
  cc : Tendsto (fun n => (h.nests n).c) tail (𝓝 c)
  rr : Tendsto (fun n => (h.nests n).r) tail (𝓝 r)

theorem limits (hc : h.Clear) : Nonempty h.Radii := by
  obtain ⟨x,hx,hx'⟩ := h.pick hc _ (fun n => (h.nests n).low)
  obtain ⟨y,hy,hy'⟩ := h.pick hc _ (fun n => (h.nests n).mid)
  obtain ⟨z,hz,hz'⟩ := h.pick hc _ (fun n => (h.nests n).high)
  exact ⟨⟨x,y,z,le_of_tendsto_of_tendsto hx hy (Eventually.of_forall (fun n => (h.nests n).lc.le)),
    le_of_tendsto_of_tendsto hy hz (Eventually.of_forall (fun n => (h.nests n).cr.le)),
    hx',hy',hz',hx,hy,hz⟩⟩

theorem graph : ∃ a : Base → Plane, a h.u=h.src ∧ AnalyticAt ℝ a h.u ∧
    (∀ᶠ u in 𝓝 h.u, (fit p u).field.eval (a u)=0) ∧
    (∀ᶠ n in (tail:Filter ℕ), a (h.v n)=h.a n) := by
  obtain ⟨a,h₀,ha,he,hh⟩ := branch (p:=p) h.range.hp.2.2.2 (h.range.pos.trans_le h.above)
    h.zero (h.box.cap_zero h.range h.left.soft h.zero h.above).2
  refine ⟨a,h₀,ha,he,?_⟩
  filter_upwards [(h.near.prodMk_nhds h.src_lim).eventually hh] with n hn
  exact hn (h.nests n).low.zero

end WideLast
end Chambers.Ascend
