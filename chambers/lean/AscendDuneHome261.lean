import AscendDuneYard261
import AscendDuneParent261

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
variable {c : Params} {z : Plane} {b : Bool}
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

namespace Balance
def Home (b:Bool) (f:Coeff):=∃v∈yard b,Touch 1 b f v
theorem Home.same {g:Coeff} (h:Home b f) (k:Home b g) : Visit f g := by
  obtain ⟨v,hv,h⟩:=h
  obtain ⟨w,hw,k⟩:=k
  have hu (u) (hv:u∈yard b) : u.2.2.2=0 ∧ Nurture 1 b u := by
    obtain ⟨t,h,β,hg,rfl⟩:=hv
    exact ⟨rfl,nurse h hg⟩
  exact (h.spread connected hv (fun u hv=>⟨(hu u hv).1,fun _=>(hu u hv).2⟩) w hw).same k (hu w hw).2

def lift (c:Params) : Plane := (c.q,c.A/m₀ c)
theorem boundary (h:Equal.Level c) (hs:side b (u c)) (ha:(c.A-m₀ c)*sign b<0) :
    lift c ∈ base b := by
  have hk:=valid h.toSun
  refine ⟨h.left,h.right,div_pos h.pos hk,?_,(side_mul _).mpr ?_⟩
  · change side b (1-3*c.q)
    rw [show 1-3*c.q=u c by unfold u Params.k;ring];exact hs
  change 0<(1-c.A/m₀ c)*sign b
  rw [show (1-c.A/m₀ c)*sign b=-((c.A-m₀ c)*sign b)/m₀ c by field_simp;ring]
  exact div_pos (neg_pos.mpr ha) hk
theorem place (h:Equal.Level c) (hg:Good c) (hs:side b (u c)) (ha:(c.A-m₀ c)*sign b<0) :
    codeP c∈yard b := by
  let t:=lift c
  have ht:=boundary h hs ha
  have hv:A t=c.A:=div_mul_cancel₀ _ (valid h.toSun).ne'
  have hw:C t=c.C:=by
    have hj:=angle (β:=0) ht
    have hc:=h.tie
    unfold Params.θ at hj hc
    change C t+_=0 at hj
    dsimp [atP,unit,Shelf.form,t,lift,Params.k] at hj hc ⊢
    linarith only [hj,hc]
  have hd:unit t c.β=codeP c:=by
    rw [unit,hv,hw,Shelf.code,show Ascend.height c (Ascend.base c)=0 from (hg.rest h.weak).level]
    have he:=c.interpolate_e h.pos h.toSun.range.2.2.2
    rw [h.weak,sub_zero] at he
    rw [he];rfl
  refine ⟨t,ht,c.β,?_,hd⟩
  rwa [atP,hd,Shelf.recover]
theorem home (h:Touch 1 b f v) (hg:Good (param v)) (hv:v.2.2.2=0) (ht:(param v).θ=0)
    (hs:side b (u (param v))) (ha:((param v).A-m₀ (param v))*sign b<0) : Home b f := by
  have hu:=place ⟨hg.toSun,(hg.sheet hv).pole,ht,hg.away⟩ hg hs ha
  rw [Shelf.record] at hu
  exact ⟨v,hu,h⟩
end Balance
end Chambers.Ascend.Dune
