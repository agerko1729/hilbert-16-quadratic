import HoldPrime261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold
open Chambers.Affine
open Rich (den)
open Glide (I F Q T c K divF force trace derivative F_diff)
variable (P : Base) (B : Plane)
def E : Base := (((-2*B.1,B.1),(3*B.2,1)),0)
def M (p : Plane) : Plane := (p.2*(2*B.1*p.1+(3*B.2-1)*p.2),p.2*(p.1-B.1*p.2))
theorem rate (p : Plane) : Cut.changeAt (E B) p=M B p := by
  ext <;>simp [Cut.changeAt,vel,hom,E,M,Base.W,Base.a,Base.b,Base.h,Base.d,SecWeak.S] <;>ring
def inner (p:Plane):=B.1*p.1+B.2*p.2
def form (p:Plane):=SecWeak.D P.a P.b (-P.h) p+divF P p*inner B p
variable (z e : ℝ)
def axis (p:Plane):=z*p.2-p.1
def bonus (p:Plane):=(3*Q P p-p.2*divF P p)*axis z p+p.2*axis z (F P p)
def j (p:Plane):= -inner B p+e*p.2*axis z p
def J (p:Plane):=p.2^2*j B z e p
def DJ (p r : Plane) := 2*p.2*r.2*j B z e p+p.2^2*(-inner B r+e*r.2*axis z p+e*p.2*axis z r)
def amount (p:Plane):=form P B p+e*bonus P z p
def main (p:Plane):=p.2^2*amount P B z e p
def jet (p : Plane) : Plane := (J B z e p*Q P p/den P p,p.2*j B z e p*I P p/den P p)
theorem identity (p:Plane) :
    DJ B z e p (F P p)-divF P p*J B z e p+wedge (M B p) (F P p)=main P B z e p := by
  unfold main amount bonus DJ form divF M F wedge J j inner axis Q I T K c SecWeak.D
  dsimp only;ring
variable {p : Plane}
theorem smooth (h : den P p≠0) : ContDiffAt ℝ 1 (jet P B z e) p := by
  unfold jet J j den axis inner Q I T at *;fun_prop (disch:=assumption)
theorem jet_id (h : den P p≠0) : wedge (jet P B z e p) (F P p)=J B z e p := by
  unfold jet F wedge;dsimp only;field_simp;unfold den J;ring
theorem peg : jet P B z e (1,0)=0 := by simp [jet,J]
theorem J_diff {x:ℝ→Plane} {r:Plane} {q:ℝ} (hx : HasDerivAt x r q) :
    HasDerivAt (J B z e ∘ x) (DJ B z e (x q) r) q := by
  have h₁ : HasDerivAt (fun z=>(x z).1) r.1 q:=hx.fst
  have h₂ : HasDerivAt (fun z=>(x z).2) r.2 q:=hx.snd
  apply ((h₂.pow 2).mul ((((h₁.const_mul B.1).add (h₂.const_mul B.2)).neg).add
    ((h₂.const_mul e).mul ((h₂.const_mul z).sub h₁)))).congr_deriv
  simp [DJ,j,axis,inner];ring_nf;simp
theorem djet (h : den P p≠0) :
    wedge (Cut.reaction P (jet P B z e) (Cut.stage (E B)) p) (vel P.W p)=main P B z e p := by
  let x:=Flux.ray p (F P p)
  have hx : x 0=p:=by simp [x,Flux.ray]
  have hp : HasDerivAt x (F P p) 0 := Flux.ray_deriv ..
  have hd := ((smooth P B z e h).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp hx.symm
  have hc : Continuous (den P) := by unfold den Q I T;fun_prop
  have he : (fun v=>wedge (jet P B z e (x v)) (F P (x v))) =ᶠ[𝓝 0] J B z e ∘ x := by
    filter_upwards [(hc.continuousAt.comp hp.continuousAt).eventually_ne (show den P (x 0)≠0 by rwa [hx])] with t hz
    exact jet_id P B z e hz
  have hq:= (Flux.wedge_rate hd (F_diff P hp)).unique ((J_diff B z e hp).congr_of_eventuallyEq he)
  simp only [comp_apply,hx] at hq
  have hr:= trace P p (jet P B z e p) (F P p)
  rw [jet_id P B z e h] at hr
  rw [Cut.stage_reaction,force,rate,derivative,←identity P B z e p]
  unfold wedge FourCycles.wedge at *
  simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add]
  linear_combination hq-hr


end Chambers.Sct.Hold