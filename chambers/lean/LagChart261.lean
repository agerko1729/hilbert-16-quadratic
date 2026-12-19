import LagTrap261
import DuplexDomain261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Lag
open FourCycles (Params launch markRay rayReturn)
open FourCycles.Confinement (HasRay)
open Chambers.Affine Wheel
variable {f g:Coeff} {m:Plane} {S K:Set Plane} {D J:ℝ}
open Ascend.Basin Ascend.Basin.Turn
variable {p:Params}

def poly (p:Params):Polynomial ℝ :=
  let T := Polynomial.X
  let a := Polynomial.C (R:=ℝ)
  a (p.q*(p.A*p.t)^2) - a ((1-p.A)*(p.A*p.t))*T +
    a (p.j-p.A*p.t)*T^2 + a p.e*T^3 + a p.C*T^4
theorem evalP (p:Params) (y:ℝ) : (poly p).eval y = Fence.Two.quartic p y := by
  simp [poly,Fence.Two.quartic]
theorem marks (hr:p.saddleRange) (he:p.field.eval m=0) : (zeros (central p m)).Finite:=by
  have ht:p.t≠0:=by simp [Params.t,hr.2.2.2]
  have hb:p.A*p.t≠0:=mul_ne_zero hr.1.ne' ht
  have hu:poly p≠0:=by
    intro hs
    have hv:=evalP p 0
    rw [hs] at hv
    simp [Fence.Two.quartic,hr.2.2.1,hb] at hv
  let Z:=fun y:ℝ=>(p.xNull y,y)-m
  apply ((Polynomial.finite_setOfPred_isRoot hu).image Z).subset
  intro z hz
  let x:=z+m
  have hx:p.field.eval x=0:=by rw [←centered he,show x-m=z by simp [x],field_eval];exact hz
  have hh:x.1*x.2+p.A*p.t=0:=by
    have hw:=congrArg Prod.snd hx
    simp [Params.field,FourCycles.Field.eval,FourCycles.Poly.eval,Params.t,div_eq_mul_inv] at hw ⊢
    linarith
  have hy:x.2≠0:=fun h=>hb (by simpa [h] using hh)
  have hj:x.1=p.xNull x.2:=by rw [p.xNull_eq,eq_div_iff hy];linarith
  have hrx:p.R x.2=0:=by
    have hw:=congrArg Prod.fst hx
    simp [Params.field,FourCycles.Field.eval,FourCycles.Poly.eval] at hw
    unfold Params.R;rw [←hj]
    linarith
  refine ⟨x.2,?_,?_⟩
  · change (poly p).eval _=0
    rw [evalP,Fence.Two.value hy,hrx,mul_zero]
  dsimp only [Z];rw [←hj];exact add_sub_cancel_right z m
theorem shift (he:p.field.eval m=0) (h:Prior (field (central p m)) 0 J): Prior p.field m J:=by
  obtain ⟨D,hD,h⟩:=h
  refine ⟨D,hD,?_⟩
  intro x hx
  obtain ⟨y,hy,hy',T,hT,z,h₀,h₁,hz,hn⟩:=h x hx
  refine ⟨y,hy,hy',T,hT,fun t=>z t+m,by simp [h₀,←launch_shift m],by simp [h₁,←launch_shift m],?_,?_⟩
  · intro t ht
    rw [←centered he,add_sub_cancel_right]
    exact (hz t ht).add_const m
  intro t ht
  simpa [FourCycles.markRay_iff] using hn t ht
end Chambers.Lag