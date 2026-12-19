import ZephyrWaveStone261
import ZephyrWaveAdvance261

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
def Till (f:Coeff) (p:Params) (t:ℝ):=∀s∈Ico 0 t,Stays 1 true f (cool p s)
theorem foot (ht:0<t) (hh:Till f p t):beneath f (cool p t):=by
  filter_upwards [Ioo_mem_nhdsLT (neg_neg_of_pos ht)] with x hx
  rw [cool_shift];exact hh _ ⟨by linarith only [hx.1],add_lt_of_neg_right _ hx.2⟩
theorem stage (w:Shore p) (h:Stays 1 true f p) (ht:t∈Ioc 0 (-Stream.Rill.H p)):
    Good (cool p t)∧¬circuit (model (cool p t))∧Top (cool p t):=by
  obtain ⟨m,z,k⟩:=h.1
  have hs:=w.heat ht.1.le
  have ha:0≤(cool p t).α:=by
    rw [Params.α]
    apply div_nonneg _ (add_pos zero_lt_one hs.pos).le
    rw [show (cool p t).A=p.A from rfl,force_up]
    have hh:=ht.2;unfold Stream.Rill.H at hh;linarith only [hh]
  have hv:Stream.Exit (cool p t):=by
    intro y hy hz;rw [force_up];exact add_pos (Braid.corridor k.good _ hy hz) ht.1
  have hu:=good hs.toSun hs hv
  have hB:=back hs.toSun hs ha
  refine ⟨hu,fun he=>?_,Equal.top hs.toSun hu.away hu.pure hB⟩
  rcases hs.toSun.emits hu.pure he with ho|ho
  · exact k.toGlass.heats k.rises (cook p ht.1) ho
  exact Wing.impossible ho.some hs.toSun.flip.range hB
theorem cold (g:Good (cool p t)) (hy:0<m.2) (hz:(cool p t).field.eval m=0) (ht:t< -Stream.Rill.H p):
    (cool p t).field.trace m<0:=by
  apply g.heat (b:=true) hy hz
  change (cool p t).R p.A<0
  rw [force_up];unfold Stream.Rill.H at ht;linarith only [ht]
theorem trigger (w:Shore p) (h:Stays 1 true f p) (hm:¬Home f):∃t∈Ioo 0 (-Stream.Rill.H p),∃m x,Stone f (cool p t) m x:=by
  let T:= -Stream.Rill.H p
  have ht:0<T:=by
    obtain ⟨m,z,k⟩:=h.1
    have hA:=k.toGlass.alpha.2 k.signed
    unfold T;rw [Stream.Rill.H,Stream.start w.toSun]
    exact neg_pos.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hA) (add_pos zero_lt_one w.pos))
  by_contra! hn
  have hh:Till f p T:=by
    intro v hv
    have hI:Stays 1 true f (cool p 0):=by simpa using h
    apply Duets.forever (Q:=fun t=>Stays 1 true f (cool p t)) hI _ _ v ⟨hv.1,le_rfl⟩
    · intro s _ hs
      rw [←Shelf.recover (cool p s)] at hs
      filter_upwards [(reg w.toSun).continuousAt.eventually hs.near] with u hu _
      rwa [Shelf.recover] at hu
    intro s hs he
    have hz:s<T:=hs.2.trans_lt hv.2
    obtain ⟨u,hu,hT⟩:=stage w h ⟨hs.1,hz.le⟩
    obtain ⟨m,h₁,h₂⟩:=u.toSun.forward
    have hd:=cold u h₂ h₁ hz
    have hb:=foot hs.1 he
    have hH:Hard (cool p s) m:=by
      intro x hx hi
      exact hn s ⟨hs.1,hz⟩ m x ⟨u,Braid.region u.toSun w.angle u.away.le hx hd hi.le,hu,hd,hx,hi,hb⟩
    have hr:=u.regular h₂ h₁ hd.ne hu hH hT.lower
    have hJ:=attached hb
    rw [←Shelf.recover (cool p s)] at u h₁ hd hr ⊢
    exact Stays.limit (u.known h₂ h₁ hJ.rig hr hd) hJ
  obtain ⟨u,hu,_⟩:=stage w h ⟨ht,le_rfl⟩
  have he:(cool p T).α=0:=by
    unfold Params.α
    rw [show (cool p T).A=p.A from rfl,force_up]
    simp [T,Stream.Rill.H]
  exact hm (Cove.home ⟨u,w.angle,he⟩ hu (attached (foot ht hh)))
end Tidepool

end Zephyr
end Chambers.Ascend.Dune
