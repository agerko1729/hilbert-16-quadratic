import ZephyrWaveDrop261
import ZephyrWaveDips261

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
variable {p:Params} {s w:ℝ}

namespace Tidepool
open Stream (P)
open Stream.Rill
open Arch.Arc.Loom (Scene)
open Slope (Peak)
open Slope.Ridge (pay)
variable {u d:Base} {t e T:ℝ} {i:Plane}
def Can (f:Coeff) (c:Params) (u d:Base) (t:ℝ):=∀r∈Icc (0:ℝ) 1,
  Touch 1 true f (Stream.Rill.frame c (u+t • pathD d r))→Rig 1 true (Stream.Rill.body c (u+t • pathD d r))
theorem join (h:Stone f (Stream.Rill.body c u) m x) (ht:0<t) (hg:∀s∈Ioc 0 t,Can f c u d s):
    Stays 1 true f (Stream.Rill.body c (u+t • d)):=by
  obtain ⟨s,hs,hV⟩:=((show ∀ᶠs in 𝓝[<] (0:ℝ),s∈Ioo (-t) 0 from Ioo_mem_nhdsLT (neg_neg_of_pos ht)).and h.foot).exists
  let r:= -s
  have hr:r∈Ioc 0 t:=⟨neg_pos.mpr hs.2,by dsimp [r];linarith only [hs.1]⟩
  have h₀:Stays 1 true f (Stream.Rill.body c (u+r • pathD d 0)):=by
    rw [show pathD d 0=drop by simp [pathD],lower_field h.toSun];simpa [r] using hV
  have hh:Continuous (fun y=>Stream.Rill.frame c (u+r • pathD d y)):=(frame_reg c).continuous.comp (by unfold pathD;fun_prop)
  have hk:=follow (g:=fun y=>Stream.Rill.frame c (u+r • pathD d y)) (s:=0) (t:=1) h₀
    (fun _ _=>hh.continuousAt) (fun y hy=>hg _ hr y (Ioc_subset_Icc_self hy)) 1 ⟨zero_le_one,le_rfl⟩
  have he:pathD d 1=d:=by simp [pathD]
  rw [he] at hk
  have hv:Continuous (fun y:ℝ=>Stream.Rill.frame c (u+y • d)):=(frame_reg c).continuous.comp (by fun_prop)
  apply follow (g:=fun y=>Stream.Rill.frame c (u+y • d)) (s:=r) (t:=t) hk (fun _ _=>hv.continuousAt) _ t ⟨hr.2,le_rfl⟩
  intro y hy
  have hz:=hg y ⟨hr.1.trans hy.1,hy.2⟩ 1 ⟨zero_le_one,le_rfl⟩
  rwa [he] at hz
theorem recover {b:Dike.Grid c} (hs:Shore (Stream.Rill.body c u)) (hv:b.Valid (Stream.Rill.body c u))
    (he:Solid (Stream.Rill.body c u) b.T e) (hh:Stays 1 true f (Stream.Rill.body c u)) (hm:¬Home f) (hl:c.A≤u.1):
    ∃v∈hill f b e,v.1=u.1:=by
  obtain ⟨t,ht,m,x,h⟩:=trigger hs hh hm
  let p:=Stream.Rill.body c u
  let v:=Stream.Rill.read (cool p t)
  have hw:Stream.Rill.body c v=cool p t:=by
    rw [show Stream.Rill.body c v=Stream.Rill.body (cool p t) v from rfl,body_read h.toSun]
  have hx:b.Valid (cool p t):=by
    rw [b.valid_eq (d:=cool p t) rfl rfl,ray_val hs.toSun]
    exact (b.valid_eq (d:=p) rfl rfl).mp hv
  refine ⟨v,⟨x,m,?_⟩,rfl⟩
  rw [hw]
  exact ⟨h,hl,hx,(solid_heat he hs.toSun ht.1.le).soft⟩
end Tidepool

end Zephyr
end Chambers.Ascend.Dune
