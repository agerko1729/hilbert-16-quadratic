import ZephyrBrookEnd261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {q0 : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} 
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}

open Bautin.Sky (Tent res off g)
local notation "δ₀" => Bautin.Sky.dip
namespace Zephyr
variable {p d:Params} {s w:ℝ}

namespace Bluff
open Stream.Rill Brook
open Arch.Arc.Loom (Scene)
variable {t R:ℝ} {a:Scene p (vertex p)}
theorem edge (h:Air p) (hq:p.q=1/3) (hv:0<Ascend.score p) (ht:Touch 1 true f (codeP p)):Home f:=by
  have hw:Bautin.Sky.Mismatch p:=by
    by_contra hn
    have he:0<Stream.gauge p:=(equal_gauge h.toSun h.level.le h.away h.angle hn (.inr (by unfold Params.k;rw [hq];norm_num))).2
    unfold Stream.gauge at he
    rw [h.level,zero_add] at he
    unfold Ascend.score at hv
    linarith only [he,hv]
  have hz:=ht.keep (pale h hv hw).here
  let v:=codeP p
  have hg:Good (param v):=by simpa only [v,Shelf.recover] using h.toGood
  have hh:0<(param v).θ:=h.angle
  have hs:0<Ascend.score (param v):=by simpa only [v,Shelf.recover] using hv
  let S:=fun t:ℝ=>((t,p.C),v.2)
  have hS:ContinuousAt S p.q:=by unfold S;fun_prop
  have he:S p.q=v:=rfl
  have hD:Tendsto S (𝓝[>] p.q) (𝓝 v):=he ▸ hS.tendsto.mono_left nhdsWithin_le_nhds
  have hC:ContinuousAt (fun t:Shelf.Site=>(param t).θ) v:=(expose_reg hg.left hg.right).fst.snd
  obtain ⟨t,h₀,hG,hT,hV,hA⟩:=((show ∀ᶠt in 𝓝[>] p.q,p.q<t from self_mem_nhdsWithin).and
    (hD.eventually (hg.near.and (hz.and (((Lake.score_reg hg.toSun).eventually_mem (Ioi_mem_nhds hs)).and
      (hC.eventually_mem (Ioi_mem_nhds hh))))))).exists
  have hj:(S t).2.2.2=0:=h.height
  exact Lake.home ⟨hG,hA,(hG.sheet hj).pole⟩ (.inl (hq.symm.trans_lt h₀)) (le_of_lt hV) (by simpa only [Shelf.record] using hT hj)
end Bluff

end Zephyr
end Chambers.Ascend.Dune
