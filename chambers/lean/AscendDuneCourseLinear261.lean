import AscendDuneCourseIntegral261
import AscendDuneCoursePace261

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
namespace Course
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open Bautin.Sky (Lee)
open Bautin.Sky.Pull (edited recoil)
variable {u:Flight p} {d:Base} {a r:ℝ} {g:ℝ→Params}

local notation "I" => Ioo (0:ℝ) 1

def u₁ (c:Params) (t:ℝ):=(-2/(1+t)+2*c.q/t)/speed c t
def u₂ (c:Params) (t:ℝ):=((1+c.q)*c.t-2*c.q/t*(1+c.q)*c.t^2)/speed c t
def v₁ (c:Params) (t:ℝ):=(-1/(1+t)-c.k/t)/speed c t
def v₂ (c:Params) (j:ℝ→ℝ) (t:ℝ):=
  ((1-2*c.q)*c.C+(((1+c.q)*c.t^2-j t)/t-c.C*t)*c.k/t)/speed c t
structure Path (p:Params) (g:ℝ→Params) : Prop where
  start:g p.A=p
  q:∀t,(g t).q=p.q
  C:∀t,(g t).C=p.C
  atA:∀t,(g t).A=t
  tracks:∀t∈I,Track g (wind (g t)) (speed p t)⁻¹ t
theorem Path.sun (h:Path p g) (hp:Sun p) (ht:0<t):Sun (g t):=by
  rw [←h.atA t] at ht
  have hk:(g t).k=p.k:=by unfold Params.k;rw [h.q]
  exact ⟨ht,(h.q t).symm ▸ hp.left,(h.q t).symm ▸ hp.right,(h.C t).symm ▸ hp.down,by rw [hk,h.C];exact hp.gap⟩
theorem Path.angle (h:Path p g) (t:ℝ):(g t).θ=p.θ:=by
  unfold Params.θ Params.k;rw [h.C,h.q]
theorem path (h:Sun p) (ha:p.A<1) (hl:p.θ<0):∃g,Path p g:=by
  have hI:p.A∈I:=⟨h.pos,ha⟩
  have hu₁ (t:ℝ) (ht:t∈I):ContinuousAt (u₁ p) t:=by
    have hv:=speed_C p ht
    have he:=speed_pos h ht
    have hr:=ht.1
    unfold u₁;fun_prop (disch:=positivity)
  have hu₂ (t:ℝ) (ht:t∈I):ContinuousAt (u₂ p) t:=by
    have hv:=speed_C p ht
    have he:=speed_pos h ht
    have hr:=ht.1
    unfold u₂;fun_prop (disch:=positivity)
  obtain ⟨j,hj,hJ⟩:=linear p.A p.j _ _ hI hu₁ hu₂
  have hv₁ (t:ℝ) (ht:t∈I):ContinuousAt (v₁ p) t:=by
    have hv:=speed_C p ht
    have he:=speed_pos h ht
    have hr:=ht.1
    unfold v₁;fun_prop (disch:=positivity)
  have hv₂ (t:ℝ) (ht:t∈I):ContinuousAt (v₂ p j) t:=by
    have hv:=speed_C p ht
    have he:=speed_pos h ht
    have hr:=ht.1
    have hx:=(hJ _ ht).continuousAt
    unfold v₂;fun_prop (disch:=positivity)
  obtain ⟨e,he,hE⟩:=linear p.A p.e _ _ hI hv₁ hv₂
  let g:=fun t=>fit p (t,e t,j t)
  refine ⟨g,by simp [g,he,hj,fit],fun _=>rfl,fun _=>rfl,fun _=>rfl,?_⟩
  intro t ht
  have hs:=speed_pos h ht
  have hr:=ht.1
  have hh:Sun (g t):=⟨hr,h.left,h.right,h.down,h.gap⟩
  have hA:(wind (g t)).1=speed p t:=(speed_eq (g t)).symm
  refine ⟨fun _=>rfl,fun _=>rfl,hA.trans_ne hs.ne',inv_pos.mpr hs,?_,?_,?_⟩
  · rw [hA,inv_mul_cancel₀ hs.ne'];exact hasDerivAt_id' t
  · apply (hE _ ht).congr_deriv
    unfold wind V v₁ v₂
    rw [Bautin.Sky.Pull.coef (hh.large hl)]
    simp only [lam,Params.direction,g,fit,Params.k,Params.t,div_eq_mul_inv];ring
  apply (hJ _ ht).congr_deriv
  simp only [wind,V,u₁,u₂,b₀,lam,Params.direction,g,fit,Params.t,div_eq_mul_inv];ring
end Course
end Chambers.Ascend.Dune
