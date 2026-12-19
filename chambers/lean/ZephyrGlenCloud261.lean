import ZephyrGlenTrack261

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

namespace Glen
open Stream.Rill
variable {t:ℝ} {i:Plane} {B:ℝ}
structure Rain (f:Coeff) (p:Params):Prop extends Air p where
  calm:¬circuit (model p)
  touch:Touch 1 true f (codeP p)
  cool:Ascend.score p<0
theorem Rain.nurse (h:Rain f p):Nurture 1 true (codeP p):=by
  have k:Air (param (codeP p)):=by simpa using h.toAir
  exact (k.continues (by simpa using h.calm) (.inr (.inr (by simpa using h.cool)))).2 h.touch
theorem Rain.near (h:Rain f (param v)):∀ᶠw in 𝓝 v,w.2.2.2=0 → Rain f (param w):=by
  have hT:Touch 1 true f v:=by simpa only [Shelf.record] using h.touch
  have hN:Nurture 1 true v:=by simpa only [Shelf.record] using h.nurse
  have hu:=h.toGood.rest h.level
  have hk:Still (param v) (vertex (param v)):=⟨h.toGood,h.calm,hu.zero,h.pos⟩
  obtain ⟨a,ha,hy,hz,_⟩:=Shelf.branch h.left h.pos hu.zero hu.positive
  rw [←ha] at hk
  have ht:ContinuousAt (fun w:Shelf.Site=>(param w).θ) v:=(expose_reg h.left h.right).fst.snd
  filter_upwards [hT.keep hN,hk.near hy.continuousAt,hz,(Lake.score_reg h.toSun).eventually_mem (Iio_mem_nhds h.cool),
    ht.eventually_mem (Ioi_mem_nhds h.angle)] with w hT hk hz hc ht hw
  have k:=hk hz
  exact ⟨⟨k.toGood,ht,(k.toGood.sheet hw).pole⟩,k.safe,by simpa only [Shelf.record] using hT hw,hc⟩
theorem Rain.reserve (h:Rain f p):∃c,Rain f c∧c.A≠stop c:=by
  by_cases he:p.A=stop p
  swap;exact ⟨p,h,he⟩
  have ha:Rain f (param (codeP p)):=by simpa using h
  obtain ⟨t,ht,hT⟩:=((Sheet.sign_freq false).and_eventually (Sheet.changeA_reg.eventually ha.near)).exists
  exact ⟨_,hT h.toAir.height,show p.A+t≠stop p from (he.symm.trans_lt (lt_add_of_pos_right p.A ht)).ne'⟩

structure Fence (p:Params) (i:Plane) (B:ℝ):Prop where
  start:Green p i
  protect:∀t,0≤t→Rule (run p t) i B
theorem reserve (h:Air p):∃i B,Fence p i B:=by
  obtain ⟨B,N,δ,_,hδ,_,hh⟩:=parameters h.toSun h.angle
  obtain ⟨k,hk,hg⟩:=((show ∀ᶠk in 𝓝[>] (0:ℝ),k∈Ioo 0 δ from Ioo_mem_nhdsGT hδ).and
    ((initial_green h N).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨(k,N),B,hg,fun t ht=>hh k hk (a p t,b p t,0) (within h.toSun ht)⟩
def Flow (f:Coeff) (p:Params) (i:Plane) (t:ℝ):=Rain f (run p t)∧Green (run p t) i
theorem flowing (h:Sun p) (ht:0≤t) (hh:Flow f p i t):∀ᶠu in 𝓝 t,0≤u→Flow f p i u:=by
  have he:Rain f (param (road p t)):=hh.1
  filter_upwards [(road_reg p).continuous.continuousAt.eventually he.near,green_near h ht hh.2] with u hu hv ht
  exact ⟨hu rfl,hv ht⟩

end Glen

end Zephyr
end Chambers.Ascend.Dune
