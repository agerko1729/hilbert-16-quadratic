import AscendDuneSpurWheel261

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

namespace Spur
open scoped ContDiff
local notation "bp"=>Ascend.base
variable {a:Scene p m}
local notation "atp"=>Joint.loc

variable {i l:ℝ}
namespace Wheel
open Spur.Frame (ray₀ rayD)
local notation "go" => Frame.ray

variable (k:Sheet a x l) {u:Point}

open Shelf (label)
def deltaA (p:Params) (t:ℝ):=p.A+t*p.direction.A
def deltaE (p:Params) (l t:ℝ):=p.e+t*(p.direction.e+l)
def lifted (p:Params) (l t:ℝ):=(deltaE p l t-Shelf.offset p*(1-deltaA p t))/Shelf.scale p (deltaA p t)
theorem start (p:Params) (l:ℝ):lifted p l 0=label p:=by simp [lifted,deltaA,deltaE,label]
theorem rises (h:LargerSide p) (hr:0<room p p.A):HasDerivAt (lifted p l) (l/Shelf.scale p p.A) 0:=by
  have hA:HasDerivAt (deltaA p) p.direction.A 0:=by
    unfold deltaA;exact (((hasDerivAt_id' (0:ℝ)).mul_const p.direction.A).const_add p.A).congr_deriv (one_mul _)
  have hE:HasDerivAt (deltaE p l) (p.direction.e+l) 0:=by
    unfold deltaE;exact (((hasDerivAt_id' (0:ℝ)).mul_const (p.direction.e+l)).const_add p.e).congr_deriv (one_mul _)
  have hh:deltaA p 0=p.A:=by simp [deltaA]
  have ht:=Shelf.scale_pos p p.A
  have hs:HasDerivAt (Shelf.scale p) (-Shelf.scale p p.A/room p p.A) (deltaA p 0):=by rw [hh];exact Shelf.scaleD h hr
  apply ((hE.fun_sub ((hA.const_sub 1).const_mul _)).fun_div (hs.comp _ hA) (by simpa [hh] using ht.ne')).congr_deriv
  simp only [Function.comp_apply,hh,deltaE,zero_mul,add_zero,Shelf.slope_eq (p:=p) h hr]
  field_simp;ring
theorem above_floor (h:LargerSide p) (hr:0<room p p.A) (he:E≤label p) (hl:0<l∨E<label p):
    ∀ᶠt in 𝓝 (0:ℝ),0<t→E<lifted p l t:=by
  have hd:=rises (l:=l) h hr
  rcases hl with hl|hl
  · have hc:deriv (fun t=>lifted p l t-label p) 0>0:=(hd.sub_const _).deriv.trans_gt (div_pos hl (Shelf.scale_pos ..))
    have h₀:lifted p l 0-label p=0:=by simp [start]
    filter_upwards [eventually_nhdsWithin_sign_eq_of_deriv_pos hc h₀] with t ht hP
    exact he.trans_lt (sub_pos.mp (sign_eq_one_iff.mp (ht.trans (sign_pos (sub_pos.mpr hP)))))
  have hs:E<lifted p l 0:=by rwa [start]
  exact (hd.continuousAt.eventually_mem (Ioi_mem_nhds hs)).mono (fun _ h _=>h)

theorem floor_eq (t:ℝ):label (paramP k (go (loc p x) t))=lifted p l (k.x (go (loc p x) t)):=by
  let z:=go (loc p x) t
  change ((paramP k z).e-Shelf.offset p*(1-(paramP k z).A))/Shelf.scale p (paramP k z).A=_
  rw [high,height];rfl

theorem duration {U:Point→Prop} {z:Point} (h:∀ᶠu in 𝓝 z,U u):
    ∃T>0,∀ᶠu in 𝓝 z,∀t∈Icc 0 T,U (go u t):=by
  have hc:ContinuousAt (fun v:Pg=>go v.1 v.2) (z,0):=by unfold Frame.ray;fun_prop
  have he:Tendsto (fun v:Pg=>go v.1 v.2) (𝓝 (z,0)) (𝓝 z):=by simpa using hc.tendsto
  exact Motion.duration (he.eventually h)

theorem elevation (j:Tip p m x) (hT:0<T) (hs:∀t∈Icc 0 T,Is k (go (loc p x) t)):
    0<k.x (go (loc p x) T) ∧ k.turn (go (loc p x) T)<0:=by
  have hh:=orig k j
  have hW:=k.rise (fun _ h=>(hs _ h).step) hh.le ⟨le_rfl,hT.le⟩ ⟨hT.le,le_rfl⟩ hT
  have hK:=k.down (fun _ h=>(hs _ h).step) ⟨le_rfl,hT.le⟩ ⟨hT.le,le_rfl⟩ hT
  have h₀:= (k.start.self_of_nhds (j.value _) (j.one _)).1
  simp only [Function.comp_apply,ray₀,hh,h₀] at hW hK
  exact ⟨hW,hK⟩
end Wheel

end Spur
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
