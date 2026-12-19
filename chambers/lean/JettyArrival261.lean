import JettyBest261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Jetty
open FourCycles Saddle Restoration Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
variable {p:Params} {m:Plane} {x y L I J:ℝ}
open Ascend.Basin.Peak (tail tail_le)
open Vale (Pin Core Above)
variable {a:Patch→Plane}
structure Arrival (p:Params) extends Best p where
  c:ℝ
  root:toBest.toCargo.LimitRoot c
  radius:Tendsto (fun n=>(nests n).c) tail (𝓝 c)
theorem arrival (hp:LeastSide p) (w:Pair p m):Nonempty (Arrival p):=by
  obtain ⟨h⟩:=best hp w
  obtain ⟨φ,hm,c,hr,hc⟩:=h.toCargo.tight (h.equal.1.symm ▸ hp.right)
  let b:Cargo:=⟨h.chart,h.src,h.range,h.v ∘ φ,h.a ∘ φ,h.fields.comp hm.tendsto_atTop,
    h.marks.comp hm.tendsto_atTop,fun n=>h.members (φ n),fun n=>h.nests (φ n),fun n=>h.sink (φ n)⟩
  let u:Best p:=⟨b,h.equal,fun n=>h.fixed (φ n),fun n=>h.joined (φ n),h.bound⟩
  exact ⟨⟨u,c,hr,hc⟩⟩
namespace Arrival
variable (w:Arrival p)
theorem here:Tendsto (fun n=>code (w.v n)) tail (𝓝 (code w.chart)):=w.fields.mono_left tail_le
theorem graph:∃ a,Pin w.chart w.src a:=by
  obtain ⟨a,ha,hb,hc,hd⟩:=Vale.branch (v:=code w.chart) w.range.bank w.upper w.zero w.positive
  exact ⟨a,ha,hb,hc,hd⟩
theorem focus:w.src∈w.chart.field.good:=by
  rcases w.root with h|h
  · refine ⟨w.zero,?_⟩
    rw [h.2];nlinarith [w.positive]
  exact enclosed_good h.surrounds h.zero
theorem pointed (ha:Pin w.chart w.src a):∀ᶠ n in (tail:Filter ℕ),a (code (w.v n))=w.a n:=by
  filter_upwards [(w.here.prodMk_nhds (w.marks.mono_left tail_le)).eventually ha.only] with n hn
  exact hn (w.nests n).low.zero
theorem strong (ht:w.chart.field.trace w.src<0):Cross w.chart w.src w.c:=
  w.root.resolve_left fun h=>ht.ne h.2
end Arrival
end Chambers.Jetty