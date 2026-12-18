import ShoalProper261
/-! The weak conditional integral is the derivative
    of the actual saddle splitting. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open Fade (Quint score axis Domain tower canvas cap ink paint above alpha_paint is_tower)

open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
namespace Route
open ChamberWeakPath (Family curve)
open ChamberWeakWall (Wall)
open Wire (Way)
open Fade.Route (walk bounded hit read_height walk_deriv begin_walk)
variable {c:Knot v} {j:ℝ}
variable (k:Wall (decode v)) (L:Way a c j) (X:ℝ)
theorem derivative (s:Fork v c):HasDerivAt (s.gap ∘ walk k X) (ChamberWeakPath.rate c X) 0:=by
  have hj:(-1:ℝ)^2=1:=by norm_num
  have hk:(1:ℝ)^2=1:=by norm_num
  have hm:∀ t∈Ici (0:ℝ),(-1:ℝ)*t≤0:=by intro t ht;simpa using ht
  have hn:∀ t∈Iic (0:ℝ),(1:ℝ)*t≤0:=by intro t ht;simpa using ht
  have h₁:Tendsto (fun t:ℝ=>(-1:ℝ)*t) atTop atBot:=by simpa using tendsto_neg_atTop_atBot (G:=ℝ)
  have h₂:Tendsto (fun t:ℝ=>(1:ℝ)*t) atBot atBot:=by simp only [one_mul];exact tendsto_id
  have hh:=(ChamberWeakPath.splits k c X _ _ (bounded k s.left X hj hm h₁) (bounded k s.right X hk hn h₂)).2.2
    (hit k s.left X hj hm) (hit k s.right X hk hn)
  simpa only [read_height,Fork.gap,comp_def] using hh

theorem measure (p:Board v c):HasDerivAt (p.gap ∘ walk k X) (ChamberWeakPath.rate c X) 0:=by
  have ht:=(p.analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (walk_deriv k X) (begin_walk k X).symm)
  rw [p.derivative] at ht
  refine ht.congr_deriv ?_
  exact (p.S.analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (walk_deriv k X) (begin_walk k X).symm).unique
    (derivative k X p.S)

theorem remove (hw:High (decode v)) (he:ChamberLoopMass.General (decode v)) (hi:circuit (F v)):
    ∃ x∈Ioo 0 (ChamberWeakPath.bound (decode v)),∃c:Knot v,∃p:Board v c,deriv (p.gap ∘ walk k x) 0<0:=by
  obtain ⟨m,hm,hc⟩:=hw.curl hi
  obtain ⟨z⟩:=hm.curve hw hc
  obtain ⟨c,_,hc,_,hk,_⟩:=ChamberSingleLoop.general he z
  obtain ⟨p⟩:=Shoal.make hm hw hc hk.2.1
  obtain ⟨x,hx,hd,_⟩:=ChamberWeakPath.variation k c
  exact ⟨x,⟨hx.1,hx.2.1⟩,c,p,(measure k x p).deriv.trans_lt hd⟩
end Route

end Chambers.Sct.Jump.Shoal
