import AscendDuneCourseVector261
import AscendDuneCourseTrack261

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
open FourCycles (Poly Field)
def driver (h:Sun p) (ht:p.θ<0) (hk:κ p<0):
    Load.Driver p.flipped (0,turned p (wind p)) where
  shift:=response p
  smooth y hy:=by unfold response Bautin.Sky.Pull.square;fun_prop (disch:=positivity)
  positive y hy:=(mul_pos (mul_pos (mul_pos (neg_pos.mpr hk) h.left) h.k_pos) hy).trans_le (margin h hk hy)
  correction:=correction p
  rate:=by
    intro s t hd hy
    let F:=p.flipped.field
    let b:=bpoly p
    have hz:HasDerivAt s (FourCycles.Retention.jac F (s t) (s t)+
        (F.eval (s t)-FourCycles.Retention.jac F (s t) (s t))) t:=
      hd.congr_deriv (by dsimp [F];abel)
    have hb:HasDerivAt (fun t=>b.eval (s t)) (b.dx (s t)*(F.eval (s t)).1+b.dy (s t)*(F.eval (s t)).2) t:=
      (FourCycles.Retention.field_rate ⟨b,b⟩ hd).fst
    have hw:=FourCycles.Retention.variation_rate F hd hz
    have hv:HasDerivAt (fun t=>(s t).2^2/(1+(s t).2))
        ((2*(s t).2+(s t).2^2)/(1+(s t).2)^2*(F.eval (s t)).2) t:=by
      have hY:HasDerivAt (fun t=>(s t).2) (F.eval (s t)).2 t:=hd.snd
      apply ((hY.fun_pow 2).fun_div (hY.const_add 1) (by positivity)).congr_deriv
      dsimp [F];ring
    apply ((hb.fun_add (hv.const_mul (κ p))).fun_sub (hw.const_mul (Bautin.Sky.Pull.factor p))).congr_deriv
    unfold correction
    dsimp only [b,F]
    linarith only [vector_eq (h.large ht) hy]
def scale (u:Load.Driver p (0,d)) (ha:0<a):Load.Driver p (0,a • d) where
  shift y:=a*u.shift y
  smooth y hy:=contDiffAt_const.mul (u.smooth _ hy)
  positive y hy:=mul_pos ha (u.positive _ hy)
  correction z:=a*u.correction z
  rate:=by
    intro s t hd hy
    apply ((u.rate hd hy).const_mul a).congr_deriv
    unfold FourCycles.wedge Joint.Regular.vector
    dsimp;ring

theorem Track.flipped (h:Track g d a t) (hp:0<(g t).A):
    Track (fun x=>(g x).flipped) (turned (g t) d) (a/(g t).A^2) t:=by
  refine ⟨h.q,h.C,neg_ne_zero.mpr h.ne,div_pos h.pos (sq_pos_of_pos hp),?_,?_,?_⟩
  · apply ((hasDerivAt_const _ (1:ℝ)).fun_div h.A hp.ne').congr_deriv
    simp only [turned];ring
  · apply (h.e.fun_neg.fun_div h.A hp.ne').congr_deriv
    simp only [turned];ring
  apply (h.j.fun_div (h.A.fun_pow 2) (pow_ne_zero 2 hp.ne')).congr_deriv
  dsimp [turned];field_simp
theorem Track.route (h:Track g d a t):
    HasDerivAt (fun x=>Ascend.base (g x)) (a • d) t:=
  h.A.prodMk (h.e.prodMk h.j)
theorem Track.fixed (h:Track g d a t) (x:ℝ) : fit (g t) (Ascend.base (g x))=g x:=by
  unfold fit Ascend.base
  rw [←h.q x,←h.C x]
theorem Track.passive (h:Track g (wind (g t)) a t) (hp:Good (g t)) (ht:(g t).θ<0) (hk:κ (g t)<0)
    (hh:MotionEnds.Before n b f g s t) (hs:s<t):LowerHard (g t):=by
  have hu:=h.flipped hp.pos
  exact Channel.no_back hp hh hs hu.fixed hu.route (scale (driver hp.toSun ht hk) hu.pos)
end Course
end Chambers.Ascend.Dune
