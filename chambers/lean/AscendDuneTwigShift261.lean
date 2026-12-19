import AscendDuneTwigClean261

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

open Design (pressure)
open Knit.Design (setR)
variable {a:Design p} {H:Signed (field (model p)) (vertex p)}
variable {d:Plane} {u w:Shelf.Site}

def walk (d:Plane) (q:Key) (t:ℝ):Key:=(q.1,q.2.1+t*d.1,q.2.2+t*d.2)
def shift (d:Plane) (u:Shelf.Site) (t:ℝ):=put (walk d (key u) t) u.2.2.2
@[simp] theorem walk_zero (d:Plane) (q:Key):walk d q 0=q:=by simp [walk]
@[simp] theorem shift_zero (d:Plane) (u:Shelf.Site):shift d u 0=u:=by simp [shift]
theorem shift_reg (d:Plane):Continuous (fun u:Shelf.Site×ℝ=>shift d u.1 u.2):=by
  unfold shift put key walk;fun_prop
theorem Field.disturb (h:Field p b):∃d,0<deriv (pressure ∘ walk d (stem p)) 0:=by
  have hr:Shelf.red p p.A p.e=p.β:=by
    unfold Shelf.red
    rw [p.interpolate_e h.pos h.toSun.bank.ne',h.zero]
    ring
  have hg:∀d t,(pressure ∘ walk d (stem p)) t=Shelf.power p (p.A+t*d.1) (p.e+t*d.2):=fun _ _=>rfl
  by_cases he:p.q*p.A-p.k=0
  · have hs:=h.score
    unfold Ascend.score at hs
    rw [he,zero_mul,zero_add] at hs
    have ht:p.θ=0:=(mul_eq_zero.mp hs).resolve_left (mul_pos h.k_pos (sq_pos_of_pos (add_pos zero_lt_one h.pos))).ne'
    let d:Plane:=(1,-(p.C+(1+p.q)*p.t^2))
    have hu:(pressure ∘ walk d (stem p))=fun t=>t*(p.q*p.β):=by
      funext t
      rw [hg];unfold Shelf.power;rw [ht,←hr]
      unfold Shelf.red d;dsimp
      linear_combination ((p.C+(1+p.q)*p.t^2)*(1-p.A)-p.e)*he
    exact ⟨d,by rw [hu,((hasDerivAt_id' _).mul_const _).deriv,one_mul];exact mul_pos h.left h.away⟩
  let d:Plane:=(0,-(p.q*p.A-p.k))
  have hu:(pressure ∘ walk d (stem p))=fun t=>t*(p.q*p.A-p.k)^2:=by
    funext t
    have hs:=h.score
    unfold Ascend.score at hs
    rw [←hr] at hs
    rw [hg]
    unfold Shelf.power Shelf.red d at *
    dsimp;linear_combination hs
  exact ⟨d,by rw [hu,((hasDerivAt_id' _).mul_const _).deriv,one_mul];exact sq_pos_of_ne_zero he⟩
def slopeTest (a:Design p) (H:Signed (field (model p)) (vertex p)) (u:Shelf.Site) (x:ℝ):=
  DN (a.gap H) (setR u x)
def pathTest (a:Design p) (H:Signed (field (model p)) (vertex p)) (b:Bool) (d:Plane) (u:(Shelf.Site×ℝ)×ℝ):=
  slopeTest a H (shift d u.1.1 u.2) u.1.2*sign b
theorem zero_set (h:Rest p):setR (codeP p) 0=origin (stem p):=by unfold setR;rw [h.level];rfl
theorem smoothTest (a:Design p) (H:Signed (field (model p)) (vertex p)):
    ContDiffAt ℝ 2 (fun u:Shelf.Site×ℝ=>slopeTest a H u.1 u.2) (codeP p,0):=by
  have he:=a.regular H
  rw [←zero_set a.weak.rest] at he
  exact he.comp (f:=fun u:Shelf.Site×ℝ=>setR u.1 u.2) (codeP p,0) (by unfold setR key;fun_prop)
theorem zero_test (h:Field p b) (a:Design p) (H:Signed (field (model p)) (vertex p)):
    slopeTest a H (codeP p) 0=0:=by
  rw [slopeTest,zero_set h.rest,(a.identity H).self_of_nhds,a.pressure_eq,h.score,zero_mul]
end Twig
end Arch
end Chambers.Ascend.Dune
