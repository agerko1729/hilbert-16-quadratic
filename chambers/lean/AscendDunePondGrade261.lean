import AscendDunePondStep261
import AscendDunePondClose261
import AscendDuneSplashFlow261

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

namespace Boom
open Ends (Border)
local notation "bp"=>Ascend.base
variable {L R i:ℝ}

namespace Splash
open Course (signal precedes)
open Bautin.Sky.Flight (wing)
variable {u:Flight p} {d:Base} {v:Base}

namespace Pond
open Twig (Design Pole)
open Knit (stem Vars Graph frame)
open Squeeze (Sight)
local notation "DN"=>Knit.D
variable {u:Row}

open Shelf (forcing label)
def form (v:Base):Params:=⟨v.1,v.2.1,0,0,0⟩
def fieldKey (v:Base) (A:ℝ):Key:=((v.1,v.2.1),A,forcing (form v) A v.2.2)
def gauge (p:Params) (z:Base×ℝ):=Design.pressure (fieldKey z.1 (p.A+z.2))

@[simp] theorem fieldKey_eq (p:Params):fieldKey (markL p) p.A=stem p:=by
  change ((p.q,p.C),p.A,forcing p p.A (label p))=_
  rw [Shelf.label_force];rfl
theorem pane_reg {w:Row} (h:Sun (param w.1)) (he:0<room (param w.1) (param w.1).A):ContinuousAt pane w:=by
  have hq:0<w.1.1.1:=h.left
  have hk:0<1-w.1.1.1:=h.k_pos
  change 0<1+w.1.1.1-(1-w.1.1.1)*w.1.2.1 at he
  unfold pane markL Shelf.label Shelf.offset Shelf.scale Shelf.room Params.k Shelf.form
  dsimp;fun_prop (disch:=positivity)
theorem pane_core (h:Up p):ContinuousAt pane (pt p 0):=pane_reg (by simpa [pt] using h.toSun) (h.clear le_rfl)
theorem key_reg (h:Sun p) (he:0<room p p.A):
    AnalyticAt ℝ (fun u:Base×ℝ=>fieldKey u.1 u.2) (markL p,p.A):=by
  have hq:0<(markL p,p.A).1.1:=h.left
  have hk:0<1-(markL p,p.A).1.1:=h.k_pos
  change 0<1+(markL p,p.A).1.1-(1-(markL p,p.A).1.1)*(markL p,p.A).2 at he
  apply ContDiffAt.analyticAt
  unfold fieldKey Shelf.forcing Shelf.offset Shelf.scale Shelf.room Params.k form
  dsimp;fun_prop (disch:=positivity)
theorem gauge_reg (h:Up p):AnalyticAt ℝ (gauge p) (markL p,0):=by
  have hg:AnalyticAt ℝ Design.pressure (stem p):=by
    have hq:0<(stem p).1.1:=h.left
    have hk:0<1-(stem p).1.1:=h.k_pos
    apply ContDiffAt.analyticAt
    unfold Design.pressure Design.base Shelf.grade Shelf.power Shelf.red Params.t Params.θ Params.k Shelf.form put
    dsimp;fun_prop (disch:=positivity)
  have ha:AnalyticAt ℝ (fun u:Base×ℝ=>(u.1,p.A+u.2)) (markL p,0):=
    analyticAt_fst.prod (analyticAt_const.add analyticAt_snd)
  have hv:AnalyticAt ℝ (fun u:Base×ℝ=>fieldKey u.1 (p.A+u.2)) (markL p,0):=
    (key_reg h.toSun (h.clear le_rfl)).comp_of_eq ha (by simp)
  exact hg.comp_of_eq hv (by simp)
theorem grade_eq (p q:Params):gauge p (markL q,q.A-p.A)=Shelf.grade q:=by
  simp only [gauge,add_sub_cancel,fieldKey_eq];rfl
theorem gauge_zero (h:Up p):gauge p (markL p,0)=0:=by simpa using (grade_eq p p).trans h.grade
theorem slope (j:Up p):0<deriv (fun t=>gauge p (markL p,t)) 0:=by
  let q:=fun t:ℝ=>p.A+t
  let e:=fun t=>forcing p (q t) (label p)
  have hs:=j.clear le_rfl
  have hp:0<p.direction.A:=j.F
  have he:q 0=p.A:=add_zero _
  have hr:e 0=p.e:=by simp [e,he]
  have hA:HasDerivAt q 1 0:=(hasDerivAt_id' _).const_add p.A
  have hS:HasDerivAt (Shelf.scale p) (-Shelf.scale p p.A/room p p.A) (q 0):=by rw [he];exact Shelf.scaleD j.side hs
  have hE:HasDerivAt e (p.direction.e/p.direction.A) 0:=by
    apply (((hA.const_sub 1).const_mul _).fun_add ((hS.comp _ hA).const_mul _)).congr_deriv
    rw [Shelf.slope_eq j.side hs]
    unfold label
    have ht:=Shelf.scale_pos p p.A
    field_simp;ring
  have hB:HasDerivAt (fun t=>Shelf.red p (q t) (e t)) ((-p.k*p.θ-p.β/(1+p.A))/p.direction.A) 0:=by
    apply (((hA.const_sub 1).const_mul (p.C+(1+p.q)*p.t^2)).fun_sub hE).congr_deriv
    rw [←Shelf.red_rate j.side j.focus]
    field_simp
  have hg:HasDerivAt (fun t=>Shelf.power p (q t) (e t)) (Shelf.rise p/p.direction.A) 0:=by
    apply ((((hA.const_mul p.q).sub_const p.k).fun_mul hB).fun_add
      ((((hA.const_add 1).fun_pow 2).const_mul p.k).mul_const p.θ)).congr_deriv
    simp only [he,hr,Shelf.red_eq j.focus,Nat.reduceSub,Nat.cast_ofNat,pow_one,Shelf.rise]
    field_simp
  exact hg.deriv.trans_gt (div_pos (Shelf.rise_pos j.side j.focus ((Shelf.grade_zero j.focus).mpr j.flat) j.short) hp)
end Pond
end Splash

end Boom
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
