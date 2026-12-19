import AscendDuneTwigProbe261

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

namespace Twig
open FourCycles.Confinement (Signed HasRay)
open RootsChart (cut Smooth)
open Knit (frame origin stem key put frame_origin frame_reg put_stem Vars M W D Row Key W_coeff W_smooth M_smooth yard)
local notation "DN" => Knit.D
local notation "origin" => Knit.origin
variable {L R:ℝ}

open FourCycles.Confinement.Hopf (Bands band_birth inner_sign near_good)
open FourCycles.Confinement (LyapOrder)
variable {b:Bool}

structure Field (p:Params) (b:Bool):Prop extends Pole p where
  score:Ascend.score p=0
  direction:0<(5-Focused.strength p)*sign b
  clean:Hopf.Clean (model p) (vertex p)
theorem Field.flat (h:Field p b):Hopf.first (model p) (vertex p)=0:=by
  have he:=h.rest.first
  rw [h.score,mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ h.rest.freq_pos.ne')
theorem Field.order (h:Field p b):∃P:LyapOrder (field (model p)) (vertex p) 4,0<P.c*sign b:=by
  obtain ⟨_,_,P,hP,_⟩:=Hopf.quintic h.clean.zero h.clean.trace h.clean.positive h.flat (h.rest.second h.flat h.direction)
  exact ⟨P,by simpa [Hopf.flip] using hP⟩
def Dips (b:Bool) (c:Params) (m:Plane) (L:ℝ):=∃r∈Ioo 0 L,Δ c m r*sign b<0
theorem turn (h:Rig 2 b c) (hy:0<m.2) (he:c.field.eval m=0) (hk:∀x,Cross c m x→x<L):Dips b c m L:=by
  obtain ⟨u,z,h⟩:=h
  have hh:u=m:=h.toSun.upper_eq h.pure hy he h.up h.zero
  subst u
  obtain ⟨x,hx⟩:=h.toGlass.cross (by decide)
  let F:=fun r=>Δ c m r*sign b
  have hz:F x=0:=mul_eq_zero_of_left (sub_eq_zero.mpr hx.fix) _
  by_contra! hn
  have hM:IsLocalMin F x:=by
    filter_upwards [Ioo_mem_nhds hx.ray.pos (hk x hx)] with y hy
    rw [hz];exact le_of_not_gt (fun he=>hn ⟨_,hy,he⟩)
  have he:=hM.deriv_eq_zero
  have hA:AnalyticAt ℝ (Δ c m) x:=(hx.ray.regular hx.zero).1.sub analyticAt_id
  have hr:=hA.differentiableAt.hasDerivAt.mul_const (sign b)
  rw [hr.deriv] at he
  exact (mul_ne_zero (Duets.regular_cross h.live hx) (by cases b <;> norm_num [sign])) he
theorem Field.hits (h:Field p b) (a:Design p) (hL:0<L):
    ∀ᶠv in 𝓝 (codeP p),∀x,Cross (param v) (a.mark v) x→x<L:=by
  have hw:Tendsto (fun v=>(model (param v),a.mark v)) (𝓝 (codeP p)) (𝓝 (model p,vertex p)):=by
    simpa [a.point] using ((Shelf.works (v:=codeP p) h.left).prodMk a.reg.continuousAt).tendsto
  filter_upwards [hw.eventually (h.clean.capture hL)] with v hv x hx
  rw [model_field] at hv
  have hr:FourCycles.launch (a.mark v) x∈Metric.ball (a.mark v) L:=(hv _ hx.periodic).2 hx.launch_mem
  simpa [Metric.mem_ball,FourCycles.launch,Prod.dist_eq,Real.dist_eq,abs_of_pos hx.ray.pos,max_eq_left hx.ray.pos.le] using hr
end Twig
end Arch
end Chambers.Ascend.Dune
