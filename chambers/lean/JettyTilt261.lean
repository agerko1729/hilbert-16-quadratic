import StrandClimbSlope261
import JettyDetect261

/-! The weak conditional integral is the derivative
    of the actual saddle splitting. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Fade
open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
namespace Route
open ChamberWeakPath (Family curve)
open ChamberWeakWall (Wall)
open Wire (Way ride spin scaled back Panel Split)
variable {c:Knot v} {j:ℝ}
variable (k:Wall (decode v)) (L:Way a c j) (X:ℝ)
theorem flex_rate (s:Wire.Flex.Split v c):HasDerivAt (s.gap ∘ walk k X) (ChamberWeakPath.rate c X) 0:=by
  have hj:(-1:ℝ)^2=1:=by norm_num
  have hk:(1:ℝ)^2=1:=by norm_num
  have hm:∀ t∈Ici (0:ℝ),(-1:ℝ)*t≤0:=by intro t ht;simpa using ht
  have hn:∀ t∈Iic (0:ℝ),(1:ℝ)*t≤0:=by intro t ht;simpa using ht
  have h₁:Tendsto (fun t:ℝ=>(-1:ℝ)*t) atTop atBot:=by simpa using tendsto_neg_atTop_atBot (G:=ℝ)
  have h₂:Tendsto (fun t:ℝ=>(1:ℝ)*t) atBot atBot:=by simp only [one_mul];exact tendsto_id
  have hh:=(ChamberWeakPath.splits k c X _ _ (bounded k s.left X hj hm h₁) (bounded k s.right X hk hn h₂)).2.2
    (hit k s.left X hj hm) (hit k s.right X hk hn)
  simpa only [read_height,Wire.Flex.Split.gap,comp_def] using hh

theorem flex_measure (p:Wire.Flex.Panel v c):HasDerivAt (p.gap ∘ walk k X) (ChamberWeakPath.rate c X) 0:=by
  have ht:=(p.analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (walk_deriv k X) (begin_walk k X).symm)
  rw [p.derivative] at ht
  refine ht.congr_deriv ?_
  exact (p.S.analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (walk_deriv k X) (begin_walk k X).symm).unique
    (flex_rate k X p.S)

end Route
end Chambers.Sct.Jump.Fade
namespace Chambers.Jetty
open FourCycles
open Sct.Jump (F Knot decode Site)
open Sct.Jump.Wire.Flex (Panel)
open Sct.Jump.Fade.Route (walk)
open ChamberWeakWall (Wall)
variable {v:Site} {m:Plane}
theorem tilted (hw:Wall (decode v)) (h:Trident.Sound (decode v) m) (hg:0<Trident.G (decode v))
    (ht:(decode v).field.trace m≤0) (hc:circuit (F v)):
    ∃ X∈Ioo 0 (ChamberWeakPath.bound (decode v)),∃ c:Knot v,∃ P:Panel v c,deriv (P.gap ∘ walk hw X) 0<0:=by
  obtain ⟨s,hs⟩:=Crest.tip h.toArea hw.cp
  obtain ⟨z⟩:=bridge h hg hs hc
  obtain ⟨y,hy,hy',hR⟩:=underneath h ht
  obtain ⟨c,t,hc,_,hd,_⟩:=ChamberNegativeAction.connection z hw.lo h.dn hw.cp h.alpha hw.bp hy hy' hR
  obtain ⟨P⟩:=gauge h.toArea hs hc hd
  obtain ⟨X,hX,he,_⟩:=ChamberWeakPath.variation hw c
  exact ⟨X,⟨hX.1,hX.2.1⟩,c,P,(Sct.Jump.Fade.Route.flex_measure hw X P).deriv.trans_lt he⟩
end Chambers.Jetty