import AscendDuneBoomZero261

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
namespace Arch
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Params)
open Channel (Drag Hitch)
open Bautin.Sky (Mismatch)
variable {v:Shelf.Site}

open FourCycles.One (largeRadius index)
variable {a b:ℝ}

open Dune.Course (Lift Track pace power coeff transport)
variable {g:ℝ→Params} {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}

namespace Arc
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
variable {b:Positive.Profile} {E:ℝ}

open FourCycles.Variation (κ)
open Motion (col Q)
open Joint (loc)

namespace Loom
open Knit (Key put key)
variable {u w:Shelf.Site} {D:Shelf.Site→ℝ}

namespace Boom
open Ends (Border)
local notation "bp"=>Ascend.base
variable {L R i:ℝ}

def Floor (p:Params) (m:Plane):=∀y,0<y→ Duets.Stem p m y → 0≤Δ p m y

theorem limit_floor (h:Border 2 f p m x i k):Floor p m:=by
  intro y hy hs
  let q:=fun n=>fit p (h.v n)
  have huv:=h.field_lim.prodMk_nhds h.mark_lim
  have hc:=((hs.part hy).near h.zero).1 y ⟨le_rfl,le_rfl⟩
  suffices he:∀ᶠn in atTop,Duets.Stem (q n) (h.z n) y from
    ge_of_tendsto (hc.tendsto.comp huv) (he.mono fun n hn=>(pair (h.data n)).floor hn hy)
  rcases h.limit with ⟨_,hh⟩|hh
  · have hw:=h.good.toSun.well h.side.theta h.good.pure h.hy h.zero
    filter_upwards [huv.eventually (hs.weak hw hh)] with n hn
    exact hn (h.data n).edge.zero
  obtain ⟨s,hp,hv⟩:=exists_between hh.ray.pos
  filter_upwards [huv.eventually ((hs.part hp).near h.zero).2,
    h.ray_lim.eventually (Ioi_mem_nhds hv)] with n hn hr
  obtain ⟨R,hR⟩:=(pair (h.data n)).outer
  intro u hu
  rcases le_or_gt u s with he|he
  · exact hR.stem u ⟨hu.1,(he.trans_lt (hr.trans (hR.free _ (h.data n).edge))).le⟩
  exact hn u ⟨he.le,hu.2⟩
theorem Floor.hot (h:Floor p m) (j:Red p m x) (hs:LargerSide p) (hd:deriv (Δ p m) x=0):
    0< iteratedDeriv 2 (Δ p m) x:=by
  by_contra! hv
  obtain ⟨R,hR,hW⟩:=Duets.longer j.edge
  obtain ⟨y,hy,hn⟩:=((show ∀ᶠy in 𝓝[>] x,y∈Ioo x R from Ioo_mem_nhdsGT hR).and
    (falls j hs hd hv)).exists
  exact hn.not_ge (h _ (j.edge.ray.pos.trans hy.1) (fun _ hr=>hW _ ⟨hr.1,hr.2.trans hy.2.le⟩))
theorem Floor.score (h:Floor p (vertex p)) (w:Rest p) (hg:Good p) (ht:p.θ<0):0≤Ascend.score p:=by
  by_contra! hn
  have hw:=hg.toSun.well ht hg.pure w.pos w.zero
  obtain ⟨R,hR,hS⟩:=Duets.weak_uniform hw w.weak
  obtain ⟨y,hy,_,hd⟩:=inner_dip w hn hR
  exact hd.not_ge (h y hy.1 (fun _ hr=>hS.self_of_nhds w.zero _ ⟨hr.1,hr.2.trans hy.2.le⟩))
theorem Floor.empty (h:Floor p (vertex p)) (w:Rest p) (hg:Good p) (ht:p.θ<0):∀x,¬Cross p (vertex p) x:=by
  intro x hx
  have hd:=terminal_falls w ht (h.score w hg ht) x hx
  obtain ⟨y,hy,hs,hn⟩:=descent hx hd.le (fun he=>by
    have hr:deriv (Δ p (vertex p)) x=0:=(gap_derivs (hx.ray.regular hx.zero).1).1.trans (sub_eq_zero.mpr he)
    exact (hd.ne hr).elim)
  exact hn.not_ge (h y (hx.ray.pos.trans hy) hs)

end Boom
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
