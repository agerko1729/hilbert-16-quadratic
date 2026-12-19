import AscendDuneSillSpeed261
import AscendDuneSillTilt261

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

namespace Sill
open Basin (Area)
variable {i:Plane} {B:ℝ} {u d:Base}

open Braid (Facet)
open Arch.Knit (key put)
open Motion (col)
open Joint (loc)
variable {a:Scene p m} {k:Fold a x}
variable (r:Road k.value (codeP p)) (d:Base)
local notation "home" => (read p,(0:ℝ))

open Dune.Course (Track)
def Ready (z:Base×ℝ):=DifferentiableAt ℝ (next r d) z ∧ ContinuousAt (edge r d) z∧
    Fits (game r d z) (speed r d z)∧∀ᶠv in 𝓝 z,Facet (game r d v) (ctr r d v) (edge r d v)
theorem ready (h:Facet p m x) (hs:Cue p i B d) (hj:col a.thread.val (0,speedF p d) (loc p x)=0):
    ∀ᶠv in 𝓝 home,Ready r d v:=by
  have ht:Tendsto (fun z=>(next r d z,speed r d z)) (𝓝 home) (𝓝 (read p,d)):=by
    simpa only [next₀ r d h,speed_eq r d h hj] using
      ((next_reg r d h).continuousAt.prodMk (speed_reg r d h)).tendsto
  filter_upwards [(next_reg r d h).eventually_analyticAt,(edge_reg r d h).eventually_analyticAt,
    ht.eventually (hs.around h.toSun),eventually_eventually_nhds.mpr (bends r d h)] with z hv he hg hh
  exact ⟨hv.differentiableAt,he.continuousAt,hg,hh⟩
variable {r d}
theorem Ready.facet (h:Ready r d (u,t)):Facet (game r d (u,t)) (ctr r d (u,t)) (edge r d (u,t)):=h.2.2.2.self_of_nhds
theorem Ready.code (h:Ready r d (u,t)):ContinuousAt (fun y=>codeP (game r d (u,y))) t:=by
  simp only [game,record]
  exact ((frame_reg p).continuous.continuousAt.comp h.1.continuousAt).comp
    (show ContinuousAt (fun y=>(u,y)) t by fun_prop)
theorem Ready.height (h:Ready r d (u,t)):ContinuousAt (fun y=>edge r d (u,y)) t:=
  h.2.1.comp (show ContinuousAt (fun y=>(u,y)) t by fun_prop)
theorem Ready.avoid (h:Ready r d (u,t)) (hb:∃ᶠy in 𝓝[<] t,∃a s,Braid.Pin f (game r d (u,y)) a s):
    ¬circuit (model (game r d (u,t))):=by
  let g:=fun y=>game r d (u,y)
  let p:=g t
  let x:=edge r d (u,t)
  let m:=ctr r d (u,t)
  have w:Facet p m x:=h.facet
  intro hc
  rcases w.toSun.emits w.pure hc with hF|hF
  swap;exact Wing.impossible hF.some w.toSun.flip.range (Braid.back w.toSun w.small)
  obtain ⟨b,l,n,hb',hl,hn,hw⟩:=h.2.2.1
  let v:=speedF p (wind p l (-n))
  have hh:HasDerivAt (fun y=>Ascend.base (g y)) (b • v) t:=by
    have hh:HasDerivAt (fun y=>Ascend.base (g y)) (speedF p (speed r d (u,t))) t:=
      transport (next_D r d h.1) w.toSun
    rw [hw,linear] at hh
    exact hh
  have hG:Track g v b t:=⟨fun _=>rfl,fun _=>rfl,(neg_swing w.toSun w.small).ne,hb',hh.fst,hh.snd.fst,hh.snd.snd⟩
  obtain ⟨a⟩:=scene w.toSun w.edge.pos w.edge.zero (good_det (enclosed_good w.edge.surrounds w.edge.zero))
  obtain ⟨k⟩:=Braid.fold w a
  have ht:∀ᶠy in 𝓝 t,∃m,Facet (fit p (Ascend.base (g y))) m (edge r d (u,y)):=
    ((show ContinuousAt (fun y=>(u,y)) t by fun_prop).eventually h.2.2.2).mono fun y hy=>⟨_,hy⟩
  have hj:=Braid.tangent k w hh rfl h.height rfl ht
  have h₁:col a.thread.val (0,v) (loc p x)=0:=by
    rw [show ((0,b • v):Point)=b • (0,v) by simp,col,map_smul,smul_eq_mul,mul_eq_zero] at hj
    exact hj.resolve_left hb'.ne'
  have hd:fderiv ℝ a.gap (pt p x) (crosswind p (wind p l (-n)),0)=0:=(impulse _ w.toSun w.edge _).trans h₁
  obtain ⟨L,R,hR,h₀⟩:=Braid.incident hF.some w.toSun (by linarith only [w.small.high])
    w.low a w.edge w.flat hl.le hn hd
  apply Braid.avoid hG L w.toGood hR _ hb
  intro y hy
  have he:=h₀ y hy
  change L.act v y≤_ at he
  linarith only [he]

end Sill
end Stream.Rill
end Chambers.Ascend.Dune
