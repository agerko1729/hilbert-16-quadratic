import AscendDuneArchBoard261
import AscendDuneArchChart261
import AscendDuneArchQuiet261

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
def Guarded (c:Params):=0<lo c ∧ (c.q<1/3 ∨ largeRadius c<c.A)
theorem Guarded.benign (h:Guarded c) (hp:Sun c):Benign c:=
  h.2.imp (fun h=>h.le) (fun h=>(FourCycles.One.threshold_eq hp.range hp.left hp.k_pos).mpr h.le)
theorem steady (h:Sun (param v)) : ContinuousAt (fun w:Shelf.Site=>(param w).θ) v ∧
    ContinuousAt (fun w:Shelf.Site=>largeRadius (param w)) v:=by
  have hq:0<v.1.1:=h.left
  have hk:0<1-v.1.1:=h.k_pos
  simp only [Params.θ,largeRadius,FourCycles.One.index,Params.k,Shelf.form]
  constructor <;> fun_prop (disch:=positivity)
theorem Guarded.near (h:Guarded (param v)) (hp:Sun (param v)):∀ᶠw in 𝓝 v,Guarded (param w):=by
  have he:ContinuousAt (fun w:Shelf.Site=>lo (param w)) v:=by unfold lo Params.k Shelf.form;fun_prop
  have h₁:=he.eventually_mem (Ioi_mem_nhds h.1)
  rcases h.2 with hh|hh
  · filter_upwards [h₁,continuousAt_fst.fst.eventually_mem (Iio_mem_nhds hh)] with w hu hv
    exact ⟨hu,.inl hv⟩
  filter_upwards [h₁,(steady hp).2.eventually_lt continuousAt_snd.fst hh] with w hu hv
  exact ⟨hu,.inr hv⟩
theorem Guarded.falls (h:Guarded c) (hg:Good c) (ht:c.θ<0) (hm:0<c.field.trace m):Falling c m:=by
  intro x hx
  by_contra! hn
  obtain ⟨_,hh,hq|hq⟩:=Channel.box (hg.toSun.large ht) hg.away.le hm hx hn
  · rcases h.2 with hu|hu
    · exact hq.not_gt hu
    rcases hh.either with hv|hv
    · exact hu.not_ge hv.radius
    exact hq.not_ge hv.1
  exact h.1.not_gt hq
theorem Guarded.nurture (h:Guarded (param v)) (hg:Good (param v)) (ht:(param v).θ<0) (hh:Pontoon v):
    Nurture 1 false v:=by
  apply puncture hh
  filter_upwards [h.near hg.toSun,(steady hg.toSun).1.eventually_mem (Iio_mem_nhds ht)] with w hw ht m R hm hv
  exact hw.falls hm.toGood ht hv

structure Weak (c:Params):Prop extends Good c where
  angle:c.θ<0
  pole:c.α=0
  safe:¬circuit (model c)
structure Near (f:Coeff) (c:Params):Prop extends Weak c where
  touch:Touch 1 false f (codeP c)
theorem Near.of_drag (h:Drag f c) (he:c.α=0):Near f c:=⟨⟨h.toGood,h.angle,he,h.safe⟩,h.touch⟩
theorem Near.drag (h:Near f c):Drag f c:=
  ⟨h.toGood,h.angle,h.touch,h.safe,Channel.weak_back h.toGood h.angle.le h.pole⟩
theorem Weak.rest (h:Weak c):Rest c:=h.toGood.rest h.pole
theorem Near.base (h:Near f c) (he:Channel.Base c):Balance.Home false f:=
  Channel.reach h.toGood h.pole h.safe h.angle he h.touch
def Zone (c:Params):=Guarded c ∨ Benign c ∧ Ascend.score c<0
theorem Near.nurture (h:Near f c) (he:Zone c):Nurture 1 false (codeP c):=by
  have hh:Good (param (codeP c)):=by simpa using h.toGood
  have ht:(param (codeP c)).θ<0:=by simpa using h.angle
  have hc:¬circuit (model (param (codeP c))):=by simpa using h.safe
  rcases he with he|⟨he,hw⟩
  · have h₁:Guarded (param (codeP c)):=by simpa
    exact h₁.nurture hh ht (h.touch.pontoon hh hc (by simpa using h.drag.top))
  exact nurtured hh h.touch h.toWeak.rest.level ht (by simpa) (by simpa) hc
theorem Near.hot (h:Near f c) (he:Zone c) (hx:0<x):∃u∈Ioo 0 x,Rig 1 false (cool c u):=
  Channel.hot (h.nurture he) h.toWeak.rest hx
end Arch
end Chambers.Ascend.Dune
