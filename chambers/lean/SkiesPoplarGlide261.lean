import SkiesPoplarArrive261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Poplar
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
open Vale (Pin depth)
open FourCycles.Confinement (Signed)
variable {i:Patch→Plane} {H:Signed (field (model p)) (vertex p)}

structure Glide (i:Patch→Plane) (v:Deck) (f:Coeff) (p:Params) (a r s t J:ℝ):Prop where
  pos:0<a
  light:r<s^2
  time:0<t
  stage:∀u∈Icc 0 t,Scene i v a s (code (push p a r u))
  start:(code p,i (code p))∈Trip f
  hot:∀u∈Ioc 0 t,Glow (push p a r u) (i (code (push p a r u))) J
  before:∀u∈Ico 0 t,depth (code (push p a r u))<0
  last:depth (code (push p a r t))=0
namespace Glide
variable (h:Glide i v f p a r s t J)
local notation "F" => push p a r
local notation "G" => (fun u=>code (push p a r u))
local notation "M" => (fun u=>i (code (push p a r u)))
theorem smooth : Continuous G:=(shift_reg a r).continuous.comp (continuous_const.prodMk continuous_id : Continuous (fun u:ℝ=>(code p,u)))
include h
theorem point (hu:u∈Icc 0 t):ContinuousAt M u:=(h.stage u hu).smooth.comp (f:=G) (x:=u) smooth.continuousAt
theorem clear (hu:u∈Icc 0 t) (hp:Plot (F u) (M u))
    (hv:∀ᶠx in 𝓝[<] u,Twin (F x) (M x)):¬Nonempty (Bautin.Sky.Flight (F u)):=
  avoid (h.point hu) hp h.pos h.light ((h.stage u hu).brake hp.a) hv
theorem steps (hu:u∈Ico 0 t):Rowan.Moves F M u:=by
  have hv:=Ico_subset_Icc_self hu
  have hb:=h.stage u hv
  have hd:=h.before u hu
  have he:Plot (F u) (M u)∧∃I J,Banked (F u) (M u) I J:=by
    rcases hu.1.eq_or_lt with rfl|he
    · have hh:Twin p (i (code p)):=h.start.1
      obtain ⟨x,hx,hd⟩:=hh.down
      simp only [push_zero]
      exact ⟨hh.toPlot,Sycamore.banked hx hh.sink hd⟩
    have hk:=h.hot u ⟨he,hu.2.le⟩
    exact ⟨hb.strong hk hd,hk.banked (hb.sink hd)⟩
  have hm:ContinuousAt (fun u=>model (F u)) u:=
    (model_cont (v:=G u) he.1.a.toIndex).comp (f:=G) (x:=u) smooth.continuousAt
  exact ⟨he.1,hm,he.2,h.clear hv he.1⟩
theorem owns (hu:u∈Ico 0 t):(G u,M u)∈Trip f:=by
  have hg:Twin (F 0) (M 0):=by simp only [push_zero];exact h.start.1
  obtain ⟨hh,hj⟩:=Rowan.walk hg (fun x hx=>h.steps ⟨hx.1,hx.2.trans_lt hu.2⟩) hu.1
  rw [push_zero] at hj
  exact ⟨hh,h.start.2.trans (Ash.out_join hj)⟩
theorem reaches:Coast.Gust.Basis 1 f:=by
  have hu:t∈Icc 0 t:=⟨h.time.le,le_rfl⟩
  have he:=h.stage t hu
  obtain ⟨hm,hg⟩:=he.last (h.hot t ⟨h.time,le_rfl⟩) h.last
  have hv:∀ᶠu in 𝓝[<] t,(G u,M u)∈Trip f:=by
    filter_upwards [Ioo_mem_nhdsLT h.time] with u hu using h.owns ⟨hu.1.le,hu.2⟩
  have hd:=h.clear hu (he.plot hm.toArea) (hv.mono fun _ hi=>hi.1)
  have hc:ContinuousAt (fun u=>(G u,M u)) t:=smooth.continuousAt.prodMk (h.point hu)
  have hp:(G t,M t)∈closure (Trip f):=mem_closure_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds) hv
  have hb:M t=vertex (F t):=(he.bud h.last).2
  rw [hb] at hp
  exact arrive hm hg hp hd
end Glide
end Chambers.Skies.Median.Haven.Poplar