import KeelSafe261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Keel
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}

open ChamberTimeIntegral (Column jDir)
open Ascend.Motion (col)
open Reed (lift lift_linear)
variable {σ:ℝ}
structure Heading (v:Site) (a:Site→Plane) (x σ:ℝ) (X:Column):Prop where
  gain:0<X.A
  pressure:σ*col (D a) (0,vector X) (x,v)<0
  wet:Frees v (vector X)
  clear:Clears v (vector X)
theorem free_heading (k:Peak v a) (ha:0<(decode v).α) (hq:Fixed v) (hu:Unit a v x) (hi:¬circuit (F v))
    (hσ:σ=1 ∨ σ= -1):∃ X,Heading v a x σ X:=by
  let E:=ChamberTimeIntegral.eDir
  let J:=ChamberTimeIntegral.jDir
  let A:=ChamberTimeIntegral.aDir
  have hb:0<lift a v x J:=k.bias ha hq hu
  have he:0<lift a v x E:=tilt_lift k hu
  have sign:σ*(-σ)<0:=by rcases hσ with rfl|rfl <;>norm_num
  let j(e:ℝ):=(-σ-lift a v x A-e*lift a v x E)/lift a v x J
  have hv(e:ℝ):j e*lift a v x J= -σ-lift a v x A-e*lift a v x E:=div_mul_cancel₀ _ hb.ne'
  let M(e:ℝ):Column:=⟨1,e,j e⟩
  have hl(e:ℝ):lift a v x (M e)= -σ:=by unfold M;rw [lift_linear];linarith only [hv e]
  have hp(e:ℝ)(hd:Frees v (vector (M e))):Heading v a x σ (M e):=
    ⟨one_pos,by change σ*lift a v x (M e)<0;rw [hl];exact sign,hd,.inl hi⟩

  by_cases hc:Wet v
  · exact ⟨_,hp 0 ((show Outward v (M 0) from fun hh=>(hh hc).elim).frees k.well)⟩
  by_cases hg:∃ y,Wall (decode v) y
  swap;exact ⟨_,hp 0 ((show Outward v (M 0) from fun _ z hz=>(hg ⟨z,hz⟩).elim).frees k.well)⟩
  obtain ⟨y,hy⟩:=hg
  let t:=ChamberResponse.stationary (decode v) (-y)
  let e:=(t*lift a v x J-σ-lift a v x A+1)/(lift a v x E+y*lift a v x J)
  have hh:e*(lift a v x E+y*lift a v x J)=t*lift a v x J-σ-lift a v x A+1:=
    div_mul_cancel₀ _ (add_pos he (mul_pos hy.1 hb)).ne'
  have ht:changeR (decode v) (M e) (-y)<0:=by
    apply neg_of_mul_neg_left _ hb.le
    change (1*t+e*(-y)+j e)*lift a v x J<0
    linarith only [hh,hv e]

  have hn:Outward v (M e):=fun _ z hz=>by rw [←hy.unique (k.well.well hc) hz];exact ht
  exact ⟨_,hp e (hn.frees k.well)⟩
end Chambers.Sct.Jump.Shoal.Keel
