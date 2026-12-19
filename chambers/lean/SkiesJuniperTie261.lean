import SkiesJuniperImpulse261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Juniper
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.Variation (κ b₀)
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight)
open Ascend.Joint
open Ascend.Motion (col)
open Bautin.Sky.Press (V)
open FourCycles
open Yew (pull mass)
variable {m:Maps} {p:Params} {D:Point→ℝ} {u:Point} {x y d e:ℝ}

variable {t:ℝ}


open Holly (Span)

open Cypress (cost normW worth value Fails Signal par surplus vector Critical regular_fit)
variable {z:Signal} {a b L H:ℝ}

open Bautin.Sky.Press (V shape rock rim_bound rim_D stroke tilt levy)
open Bautin.Sky.Pull (RV QV Rm)
open Dune.Course (Lift signal)
open Yew (Slack addscaled debt speed factor pull_eq)
open ChamberWeakBound (X)
theorem broad (h:Span p):0<X p:=by
  unfold X Params.k
  linarith only [h.high,h.large,mul_pos (sub_pos.mpr h.high) h.pos]
theorem stem (h:Span p) : (V p).1<0:=by
  have ha:=h.pos
  apply div_neg_of_neg_of_pos _ (by positivity)
  exact neg_neg_of_pos (broad h)
theorem edit_rate (u:Flight p) (h:Span p) (d : Base) (hy : 0<y) :
    let m:=u.tangent y
    let n:=u.ratioTerm y
    let a:=stroke p d
    RV p d m y+(a*shape p m y)*(Rm p m y-n*y^2)-n*QV p d y-(a*rock p m n y)*Flight.run p m y =
      a*levy p m y+(d.2.1-a*(V p).2.1)*y+(d.2.2-a*(V p).2.2) := by
  have he : d.1=stroke p d*(V p).1 := (div_mul_cancel₀ _ (stem h).ne).symm
  dsimp only
  have hh := (u.run_pos hy).ne'
  unfold rock tilt
  rw [mul_assoc (stroke p d) _ (Flight.run ..),sub_mul,div_mul_cancel₀ _ hh,div_mul_cancel₀ _ hh]
  unfold RV QV;rw [he];ring


variable {v:Flight p}
def rim (v:Flight p) (h:Span p):Lift v:=
  ⟨fun y=>shape p (v.tangent y) y,fun y=>rock p (v.tangent y) (v.ratioTerm y) y,fun _ hy=>rim_D v h.range hy,rim_bound v⟩

def tie (h:Slack v d e) (hp:Span p) (s:ℝ):Lift v:=
  addscaled (rim v hp) h.addend s (s*κ p)
theorem balance (h:Slack v d e) (hp:Span p) (hy:0<y) (s:ℝ):
    (tie h hp s).act (s • (pull p d e).2) y=s*κ p*(h.f y-factor v y*h.b y-debt v d e y):=by
  let k:=s • (pull p d e).2
  have hS:stroke p k=s:=by
    unfold stroke k;rw [pull_eq];exact mul_div_cancel_right₀ _ (stem hp).ne
  have he:=edit_rate v hp k hy
  dsimp only at he
  rw [hS] at he
  have hf:=h.bill hy
  change (tie h hp s).act k y=_
  have hh:k.2.1=s*((V p).2.1-κ p*e)∧k.2.2=s*((V p).2.2-κ p*d):=by unfold k;rw [pull_eq];exact ⟨rfl,rfl⟩
  rw [hh.1,hh.2] at he
  simp only [tie,Lift.act,signal,addscaled,rim,Yew.Slack.addend,Yew.debt,Yew.speed,levy] at hf he ⊢
  linear_combination he+s*(κ p)*hf

end Chambers.Skies.Median.Haven.Juniper