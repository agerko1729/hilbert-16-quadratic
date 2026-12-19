import ZephyrWaveCone261
import ZephyrWaveSafe261
import ZephyrWaveKeep261
import ZephyrSpireMixed261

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
namespace Ridge
open Arch.Arc.Loom (Road Fold)
open Braid (Facet)
open Motion (col)
open Joint (loc)
variable {a:Scene p m} {k:Fold a x}
variable (r:Road k.value (codeP p)) (d:Base)
local notation "home" => (Stream.Rill.read p,(0:ℝ))

open Dune.Course (Track)
def Ready (z:Base×ℝ):=DifferentiableAt ℝ (Stream.Rill.Sill.next r d) z ∧ ContinuousAt (Stream.Rill.Sill.edge r d) z∧
    Inside (Stream.Rill.Sill.game r d z) (Stream.Rill.Sill.speed r d z)∧∀ᶠv in 𝓝 z,Facet (Stream.Rill.Sill.game r d v) (Stream.Rill.Sill.ctr r d v) (Stream.Rill.Sill.edge r d v)
theorem ready (h:Facet p m x) (hs:Inside p d) (hj:col a.thread.val (0,speedF p d) (loc p x)=0):
    ∀ᶠv in 𝓝 home,Ready r d v:=by
  have ht:Tendsto (fun z=>(Stream.Rill.Sill.next r d z,Stream.Rill.Sill.speed r d z)) (𝓝 home) (𝓝 (Stream.Rill.read p,d)):=by
    simpa only [Stream.Rill.Sill.next₀ r d h,Stream.Rill.Sill.speed_eq r d h hj] using
      ((Stream.Rill.Sill.next_reg r d h).continuousAt.prodMk (Stream.Rill.Sill.speed_reg r d h)).tendsto
  filter_upwards [(Stream.Rill.Sill.next_reg r d h).eventually_analyticAt,(Stream.Rill.Sill.edge_reg r d h).eventually_analyticAt,
    ht.eventually (hs.near (rules h.toSun h.small h.edge h.cold h.flat.le).2 (Stream.Rill.Sill.neg_swing h.toSun h.small).ne),eventually_eventually_nhds.mpr (Stream.Rill.Sill.bends r d h)] with z hv he hg hh
  exact ⟨hv.differentiableAt,he.continuousAt,hg,hh⟩
variable {r d}
theorem Ready.facet (h:Ready r d (u,t)):Facet (Stream.Rill.Sill.game r d (u,t)) (Stream.Rill.Sill.ctr r d (u,t)) (Stream.Rill.Sill.edge r d (u,t)):=h.2.2.2.self_of_nhds
theorem Ready.code (h:Ready r d (u,t)):ContinuousAt (fun y=>codeP (Stream.Rill.Sill.game r d (u,y))) t:=by
  simp only [Stream.Rill.Sill.game,record]
  exact ((frame_reg p).continuous.continuousAt.comp h.1.continuousAt).comp
    (show ContinuousAt (fun y=>(u,y)) t by fun_prop)
theorem Ready.height (h:Ready r d (u,t)):ContinuousAt (fun y=>Stream.Rill.Sill.edge r d (u,y)) t:=
  h.2.1.comp (show ContinuousAt (fun y=>(u,y)) t by fun_prop)
theorem Ready.avoid (h:Ready r d (u,t)) (hb:∃ᶠy in 𝓝[<] t,∃a s,Stone f (Stream.Rill.Sill.game r d (u,y)) a s):
    ¬circuit (model (Stream.Rill.Sill.game r d (u,t))):=by
  let g:=fun y=>Stream.Rill.Sill.game r d (u,y)
  let p:=g t
  let x:=Stream.Rill.Sill.edge r d (u,t)
  let m:=Stream.Rill.Sill.ctr r d (u,t)
  have w:Facet p m x:=h.facet
  intro hc
  rcases w.toSun.emits w.pure hc with hF|hF
  swap;exact Wing.impossible hF.some w.toSun.flip.range (Braid.back w.toSun w.small)
  obtain ⟨b,l,n,hb',hl,hw⟩:=h.2.2.1.expose (Stream.Rill.Sill.neg_swing w.toSun w.small).ne
  let v:=speedF p (Dike.flow p l n)
  have hh:HasDerivAt (fun y=>Ascend.base (g y)) (b • v) t:=by
    have hh:HasDerivAt (fun y=>Ascend.base (g y)) (speedF p (Stream.Rill.Sill.speed r d (u,t))) t:=
      Stream.Rill.Sill.transport (Stream.Rill.Sill.next_D r d h.1) w.toSun
    rw [hw,Stream.Rill.Sill.linear] at hh
    exact hh
  have hG:Track g v b t:=⟨fun _=>rfl,fun _=>rfl,(neg_ne_zero.mpr (Stream.Rill.Sill.neg_swing w.toSun w.small).ne),hb',hh.fst,hh.snd.fst,hh.snd.snd⟩
  obtain ⟨a⟩:=Arch.Arc.Loom.scene w.toSun w.edge.pos w.edge.zero (good_det (enclosed_good w.edge.surrounds w.edge.zero))
  obtain ⟨k⟩:=Braid.fold w a
  have ht:∀ᶠy in 𝓝 t,∃m,Facet (fit p (Ascend.base (g y))) m (Stream.Rill.Sill.edge r d (u,y)):=
    ((show ContinuousAt (fun y=>(u,y)) t by fun_prop).eventually h.2.2.2).mono fun y hy=>⟨_,hy⟩
  have hj:=Braid.tangent k w hh rfl h.height rfl ht
  have h₁:col a.thread.val (0,v) (loc p x)=0:=by
    rw [show ((0,b • v):ℝ×Base)=b • (0,v) by simp,col,map_smul,smul_eq_mul,mul_eq_zero] at hj
    exact hj.resolve_left hb'.ne'
  have hd:fderiv ℝ a.gap (pt p x) (crosswind p (Dike.flow p l n),0)=0:=(impulse _ w.toSun w.edge _).trans h₁
  have hp:pay a x l=n:=by
    have he:(crosswind p (Dike.flow p l n),(0:ℝ))= -(crosswind p (Stream.Rill.wind p l (-n)),0):=by
      unfold Dike.flow crosswind;ext <;> dsimp <;> ring
    rw [he,map_neg,neg_eq_zero,Slope.Ridge.pays a w.edge w.toSun w.flat] at hd
    exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right (Slope.Ridge.priceD a w.edge w.toSun w.flat).ne')
  obtain ⟨L,R,hR,h₀⟩:=priced a (rules w.toSun w.small w.edge w.cold w.flat.le).2 w.edge w.flat hl hF.some
  simp only [phys,go,hp] at h₀
  exact Tidepool.avoid hG L w.toGood hR h₀ hb
end Ridge

end Tidepool

end Zephyr
end Chambers.Ascend.Dune
