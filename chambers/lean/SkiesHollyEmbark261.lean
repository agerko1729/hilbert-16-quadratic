import SkiesHollyRead261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Holly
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
open Larch (Bank Proper Sap Grove)

variable {m:Plane} {I J L R:ℝ}
open FourCycles FourCycles.One.Stable
open FourCycles.Confinement (disk_return horiz)
open Vale (Core Under)

variable {b:ℝ}

open Sycamore (Twin Plot Banked Pass)
variable {g:ℝ→Params} {t s:ℝ} {n:ℝ→Plane}

variable {a r u:ℝ}

variable {d:ℝ}

open Chambers.Affine Trine Coast
variable {w:Data} {r:Pole w}

theorem Span.cont (h:Span p):∀ᶠz:Patch in 𝓝 (code p),0≤(form z).α→Span (form z):=by
  have hp:Index (form (code p)):=h.toIndex
  have hu:ContinuousAt (fun z:Patch=>(form z).q) (code p):=continuousAt_fst.fst
  have hv:ContinuousAt (fun z:Patch=>(form z).C) (code p):=continuousAt_fst.snd
  have ha:ContinuousAt (fun z:Patch=>(form z).A) (code p):=continuousAt_snd.fst
  obtain ⟨y,hy,hz⟩:=h.opens
  obtain ⟨he,hh,_⟩:=params_cont hp h.pos
  filter_upwards [hp.stays,hu.eventually_const_lt h.q,hv.eventually_lt_const h.C,
    ha.eventually_const_lt h.large,he.eventually_lt (ha.mul hh) h.gap,(Ash.March.fixed_ct h.sun y).eventually_lt_const hz]
    with z hi hq hC hl hg hz he
  exact ⟨hi,hq,hC,hl,he,hg,y,hy,hz⟩
theorem coast_shape (h:r.Shore) (hp:Area h.par):Span h.par:=
  Span.build ⟨hp,h.incl,h.Cneg,h.zero h.h.zn.2.1,h.top,Haven.usable h.row h.Cneg h.head (hp.theta.trans hp.back)⟩
structure Candidate (v:Deck) (f:Coeff) (p:Params) (m:Plane):Prop extends Band v p m where
  one:Alone p m
  same:JoinedIn U f (Ash.out (model p))
def Taken (f:Coeff):=∃v p m,Candidate v f p m
theorem Taken.prepend {k:Coeff} (h:Taken f) (he:JoinedIn U k f):Taken k:=by
  obtain ⟨v,p,m,h⟩:=h
  exact ⟨v,p,m,h.toBand,h.one,he.trans h.same⟩
theorem embark (h:r.Shore) (hs:r.σ=1) (hu:Backing 1 1 w) (hm:w.m<0) (hp:Span h.par):Taken w.f:=by
  have hk:Vessel h.par (h.val w.q):=⟨hp,h.zero h.h.zn.2.1,h.top⟩
  have he:h.deck.left<0:=neg_of_mul_neg_left ((h.initial_shear hs).trans_lt hm) (h.initial_pos hs).le
  obtain ⟨j⟩:=Ash.route h hs
  obtain ⟨hf,hj⟩:=j.arrives (Ash.on_side hu)
  exact ⟨h.deck,h.par,h.val w.q,⟨hk,h.initial_fit hs,h.initial_pos hs,he⟩,⟨hk,hf⟩,hj⟩
end Chambers.Skies.Median.Haven.Holly