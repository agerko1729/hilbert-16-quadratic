import AscendDuneRillFind261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D

namespace Stream.Rill
open FourCycles Confinement Restoration One.Stable
open Arch.Arc.Loom
variable {p:Params} {s t:ℝ} {v:Shelf.Site}

variable {u:Base} {i:Plane} {B:ℝ}
open WideLast (tail_le)
theorem Least.hits (h:Least f c i B u):∃m x,bud f (body c u) x∧
    (body c u).field.eval m=0 ∧ 0<m.2 ∧
    ((x=0∧(body c u).field.trace m=0)∨Cross (body c u) m x):=by
  let p:=body c u
  have hg:Good p:=h.good
  obtain ⟨m,he,hy⟩:=hg.toSun.forward
  let w:=hg.toSun.bay hg.pure hy he
  obtain ⟨v,hv,hl⟩:=mem_closure_iff_seq_limit.mp h.member
  choose z r k using fun n=>(hv n).2.2.2
  have ht:Tendsto (fun n=>codeP (body c (v n))) atTop (𝓝 (codeP p)):=by
    simpa only [p,record,Function.comp_def] using (frame_reg c).continuous.continuousAt.tendsto.comp hl
  obtain ⟨a⟩:=scene hg.toSun hy he w.positive
  have hm:Tendsto z atTop (𝓝 m):=by
    rw [←a.point]
    apply (a.smooth.continuousAt.tendsto.comp ht).congr'
    filter_upwards [ht.eventually (Scene.visible a hg hy)] with n hn
    rw [Shelf.recover] at hn
    exact ((k n).toSun.upper_eq hn.2.2.pure hn.1 hn.2.1 (k n).edge.pos (k n).edge.zero).symm
  let P:Pack:=⟨p,m,w,h.angle,fun n=>body c (v n),z,r,ht,hm,fun n=>(k n).edge,fun n=>(k n).flat.le⟩
  obtain ⟨φ,hφ,x,hx,hs⟩:=P.tight
  have h₁:Tendsto (fun n=>pt (body c (v (φ n))) (r (φ n))) WideLast.tail (𝓝 (pt p x)):=
    ((ht.comp hφ.tendsto_atTop).mono_left tail_le).prodMk_nhds hs
  exact ⟨m,x,mem_closure_of_tendsto h₁ (Eventually.of_forall (fun n=>grow (k (φ n)))),he,hy,hx⟩

end Stream.Rill
end Chambers.Ascend.Dune
