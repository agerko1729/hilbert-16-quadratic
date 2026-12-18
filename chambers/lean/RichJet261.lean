import RichPush261
import SctGlideWide261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Rich
open Chambers.Affine
open Glide (I F Q T c K divF force trace derivative F_diff)
variable (P : Base)
def X := K P/P.d
def E : Base := (((-2,1),(-3*X P,0)),0)
def M (p : Plane) : Plane := (p.2*(2*p.1-3*X P*p.2),-p.2^2)
theorem rate (p : Plane) : Cut.changeAt (E P) p=M P p := by
  ext <;>simp [Cut.changeAt,vel,hom,E,M,Base.W,Base.a,Base.b,Base.h,Base.d,SecWeak.S] <;>ring
def den (p : Plane) := Q P p^2+I P p^2
def axis (p : Plane) := X P*p.2-p.1
def bonus (p : Plane) := (3*Q P p-p.2*divF P p)*axis P p+p.2*axis P (F P p)
variable (e : ℝ)
def j (p : Plane) := axis P p*(1+e*p.2)
def J (p : Plane) := p.2^2*j P e p
def DJ (p r : Plane) := 2*p.2*r.2*j P e p+p.2^2*(axis P r*(1+e*p.2)+axis P p*(e*r.2))
def amount (p : Plane) := P.d*axis P p^2+e*bonus P p
def main (p : Plane) := p.2^2*amount P e p
def jet (p : Plane) : Plane := (J P e p*Q P p/den P p,p.2*j P e p*I P p/den P p)
theorem identity (p : Plane) (h : P.d≠0) :
    DJ P e p (F P p)-divF P p*J P e p+wedge (M P p) (F P p)=main P e p := by
  unfold main amount bonus DJ divF M F wedge J j axis Q I T X K
  dsimp only;field_simp;ring
variable {p : Plane}
theorem smooth (h : den P p≠0) : ContDiffAt ℝ 1 (jet P e) p := by
  unfold jet J j den axis Q I T at *;fun_prop (disch:=assumption)
theorem jet_id (h : den P p≠0) : wedge (jet P e p) (F P p)=J P e p := by
  unfold jet F wedge;dsimp only;field_simp;unfold den J;ring
theorem peg : jet P e (1,0)=0 := by simp [jet,J]
theorem J_diff {x:ℝ→Plane} {r:Plane} {q:ℝ} (hx : HasDerivAt x r q) :
    HasDerivAt (J P e ∘ x) (DJ P e (x q) r) q := by
  have h₁ : HasDerivAt (fun z=>(x z).1) r.1 q:=hx.fst
  have h₂ : HasDerivAt (fun z=>(x z).2) r.2 q:=hx.snd
  apply ((h₂.pow 2).mul (((h₂.const_mul (X P)).sub h₁).mul ((h₂.const_mul e).const_add 1))).congr_deriv
  simp [DJ,j,axis]
theorem djet (h : den P p≠0) (hs : P.d≠0) :
    wedge (Cut.reaction P (jet P e) (Cut.stage (E P)) p) (vel P.W p)=main P e p := by
  let x:=Flux.ray p (F P p)
  have hx : x 0=p:=by simp [x,Flux.ray]
  have hp : HasDerivAt x (F P p) 0 := Flux.ray_deriv ..
  have hd := ((smooth P e h).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp hx.symm
  have hc : Continuous (den P) := by unfold den Q I T;fun_prop
  have he : (fun z=>wedge (jet P e (x z)) (F P (x z))) =ᶠ[𝓝 0] J P e ∘ x := by
    filter_upwards [(hc.continuousAt.comp hp.continuousAt).eventually_ne (show den P (x 0)≠0 by rwa [hx])] with z hz
    exact jet_id P e hz
  have hq:= (Flux.wedge_rate hd (F_diff P hp)).unique ((J_diff P e hp).congr_of_eventuallyEq he)
  simp only [comp_apply,hx] at hq
  have hr:= trace P p (jet P e p) (F P p)
  rw [jet_id P e h] at hr
  rw [Cut.stage_reaction,force,rate,derivative,←identity P e p hs]
  unfold wedge FourCycles.wedge at *
  simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add]
  linear_combination hq-hr


end Chambers.Sct.Rich