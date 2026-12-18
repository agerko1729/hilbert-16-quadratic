import AscendLast261
import AscendTightMark261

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

namespace Last
variable (h : Last p E)

def chart := fit p h.u
def tail : Ultrafilter ℕ := Ultrafilter.of atTop
theorem tail_le : (tail:Filter ℕ)≤atTop := Ultrafilter.of_le _
theorem near : Tendsto h.v tail (𝓝 h.u) := h.fields.mono_left tail_le
theorem src_lim : Tendsto h.a tail (𝓝 h.src) := h.marks.mono_left tail_le
theorem mirror (n : ℕ) (hp : OneSide p) : OneSide (fit p (h.v n)) :=
  one_fit hp (hp.pos.trans_le (h.members n).1)

def LimitRoot (r : ℝ) := (r=0 ∧ h.chart.field.trace h.src=0) ∨ Cross h.chart h.src r
theorem pick (v : ℕ → ℝ) (hv : ∀ n,Cross (fit p (h.v n)) (h.a n) (v n)) :
    ∃ r, Tendsto v tail (𝓝 r) ∧ h.LimitRoot r :=
  limit_ray ((fit_cont p).continuousAt.tendsto.comp h.near) h.src_lim h.box h.range h.left h.zero h.above hv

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

theorem limits : Nonempty h.Radii := by
  obtain ⟨x,hx,hx'⟩ := h.pick _ (fun n => (h.nests n).low)
  obtain ⟨y,hy,hy'⟩ := h.pick _ (fun n => (h.nests n).mid)
  obtain ⟨z,hz,hz'⟩ := h.pick _ (fun n => (h.nests n).high)
  exact ⟨⟨x,y,z,le_of_tendsto_of_tendsto hx hy (Eventually.of_forall (fun n => (h.nests n).lc.le)),
    le_of_tendsto_of_tendsto hy hz (Eventually.of_forall (fun n => (h.nests n).cr.le)),
    hx',hy',hz',hx,hy,hz⟩⟩

theorem good : h.src ∈ h.chart.field.good := by
  obtain ⟨w⟩ := h.limits
  rcases w.mid with ⟨_,he⟩|hv
  · have hd := (h.box.cap_zero h.range h.left.soft h.zero h.above).2
    exact ⟨h.zero,by rw [he];change 0^2<4*(fit p h.u).field.det h.src;linarith⟩
  exact FourCycles.enclosed_good hv.surrounds h.zero

theorem graph : ∃ a : Base → Plane, a h.u=h.src ∧ AnalyticAt ℝ a h.u ∧
    (∀ᶠ u in 𝓝 h.u, (fit p u).field.eval (a u)=0) ∧
    (∀ᶠ n in (tail:Filter ℕ), a (h.v n)=h.a n) := by
  obtain ⟨a,h₀,ha,he,hh⟩ := branch (p:=p) h.range.hp.2.2.2 (h.range.pos.trans_le h.above)
    h.zero (FourCycles.good_det h.good)
  refine ⟨a,h₀,ha,he,?_⟩
  filter_upwards [(h.near.prodMk_nhds h.src_lim).eventually hh] with n hn
  exact hn (h.nests n).low.zero

end Last
end Chambers.Ascend
