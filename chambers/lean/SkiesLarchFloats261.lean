import SkiesLarchBlank261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Larch
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)

open Peak (tail tail_le)
def Floats (p:Params):=code p∈closure {z:Patch|0<(form z).θ∧∃v,Sap v (form z)}
theorem Floats.tight (h:Floats p) (ht:Birch.Cool p) (v:Deck):Nonempty (Path v p):=by
  obtain ⟨a,ha,hb⟩:=mem_closure_iff_seq_limit.mp h
  let b:=fun n=>form (a n)
  choose V hh using fun n=>(ha n).2
  have hθ(n):0<(b n).θ:=(ha n).1
  have hu:Tendsto (fun n=>code (b n)) atTop (𝓝 (code p)):=hb
  have hv:=Area.closed ht.index hu (Eventually.of_forall fun n=>(hh n).area (hθ n))
  have hm:Mark p:=⟨hv,ht.pole⟩
  choose x hx using fun n=>(hh n).cross
  let d:Light:=⟨p,vertex p,hv,hm.zero,hv.pos,hm.positive,b,fun n=>vertex (b n),hu,
    (vertex_ct ht.index).tendsto.comp hu,x,hx,fun n=>((hh n).falls _ (hx n)).le⟩
  obtain ⟨φ,hφ,c,hr,hc⟩:=d.mid_tight ht.left
  refine ⟨⟨hm,c,hr,fun y hy=>?_⟩⟩
  have hF:ContinuousAt (fun z:Patch=>(model (form z),vertex (form z))) (code p):=
    (model_cont (v:=code p) ht.index).prodMk (vertex_ct ht.index)
  have hj:∀ᶠz:Coeff×Plane in 𝓝 (model p,vertex p),vel z.1 z.2=0→Top z.1 z.2 y:=
    hy.stays ((evalu ..).symm.trans hm.zero) ((Ascend.trace ..).symm.trans hm.weak)
      (by rw [←field_det,model_field];exact hm.positive)
  apply ge_of_tendsto hc
  filter_upwards [((hu.comp hφ.tendsto_atTop).mono_left tail_le).eventually (hF.eventually hj)] with i hi
  exact (hh _).before (hx _) (hi ((evalu ..).symm.trans (hh _).tree.zero))

end Chambers.Skies.Median.Haven.Larch