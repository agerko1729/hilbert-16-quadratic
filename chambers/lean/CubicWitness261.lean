import DivisorExclusion261
import WallExamples261

/-! The cubic weak-focus witness in the last secant row of
the manuscript. All coefficients are exact rationals. -/
open Set Function
noncomputable section
namespace Chambers.CubicWitness
open Beam

def F := Double.secant 11 2 (-5) 28
def V (v : Plane) : ℝ :=
  1 - (24/25)*(21*v.1+28*v.2 +
    (107*v.1^2 - 25074*v.1*v.2 + 5700*v.2^2)/50 +
    (16897*v.1^3 - 1048131*v.1^2*v.2 - 291150*v.1*v.2^2 + 77548*v.2^3)/1875)
def Q (v : Plane) :=
  1788479*v.1^4 + 2349005*v.1^3*v.2 + 1160769*v.1^2*v.2^2 - 573314*v.1*v.2^3 + 216848*v.2^4

theorem reg : ContDiff ℝ 1 V := by unfold V; fun_prop

theorem nonneg (v : Plane) : 0 ≤ Q v := by
  have h := sq_nonneg (2*1788479*v.1^2 + 2349005*v.1*v.2)
  have k := sq_nonneg (2*216848*v.2^2 - 573314*v.1*v.2)
  unfold Q
  linarith only [h,k,sq_nonneg (v.1*v.2)]

theorem identity (v : Plane) :
    phi F V (-25/24) v = -35*(v.1^2+v.2^2) - 7/15625*Q v := by
  let u := vel F v
  let y := Flux.ray v u
  have hy : HasDerivAt y u 0 := Flux.ray_deriv _ _ _
  have he : y 0 = v := by simp [y,Flux.ray]
  have a : HasDerivAt (fun t => (y t).1) u.1 0 := hy.fst
  have b : HasDerivAt (fun t => (y t).2) u.2 0 := hy.snd
  have h₁ := (a.const_mul 21).add (b.const_mul 28)
  have h₂ := ((((a.pow 2).const_mul 107).sub ((a.const_mul 25074).mul b)).add
    ((b.pow 2).const_mul 5700)).div_const 50
  have h₃ := (((((a.pow 3).const_mul 16897).sub (((a.pow 2).const_mul 1048131).mul b)).sub
    ((a.const_mul 291150).mul (b.pow 2))).add ((b.pow 3).const_mul 77548)).div_const 1875
  have h := ((((h₁.add h₂).add h₃).const_mul (24/25)).const_sub 1)
  have hd := (reg.differentiable one_ne_zero (y 0)).hasFDerivAt.comp_hasDerivAt 0 hy
  have hh := hd.unique h
  simp only [he,u] at hh
  unfold phi
  rw [hh]
  simp [Q,V,he,F,Double.trace,Double.motion]
  ring

theorem test : Beam.Test F V (-25/24) := by
  refine ⟨reg,by norm_num,?_,(-100,-1),by norm_num,?_⟩
  · intro v hv
    rw [identity]
    have hp := Affine.sq_pos hv
    unfold Affine.sq at hp
    linarith only [hp,nonneg v]
  intro t ht
  simp [V]
  linarith only [ht,sq_nonneg t,pow_nonneg ht 3]

end Chambers.CubicWitness
