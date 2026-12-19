import SpringLow261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Spring
open Offset (Raw)
open FourCycles Confinement One.Stable Ascend
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
open Surge.Fold (Book point)
open Surge.Fold.Book (W V)
open Ascend.Basin.Shove (Key)
variable {f:Coeff} {p:Raw} {m:Plane} {G:Set Plane} {x y s t M N:ℝ} {v:Key}
open Chambers.Affine
namespace Slope
variable {r:ℝ} {z:Plane}
variable (h:Dock f p M N m) (hr:Ray p r)
include h hr in
theorem first_neg:Hopf.first p.make m<0:=by
  let b:Reef.Zoom.Fit p m:=⟨h.family.leading.2.2,h.up,h.zero⟩
  let x:=Reef.Zoom.H m
  let y:=m.2
  let d:=Chambers.det p.make m
  let T:=alpha p
  have hx:0<x:=b.x
  have hy:0<y:=h.up
  have hd:0<d:=h.pos
  let n:=spin p m*(p.C*y^2+p.B*x*y-(1-p.q)*x^2+p.q*d)-T*x*d
  have he:n=x*tall p m r-y*(spin p m*bend p r m):=by
    rw [orient h.flat]
    have ht:=length hr h.flat
    dsimp only [n,tall,x,y,d,T,Reef.Zoom.H,beta,lip] at *
    linear_combination -spin p m * (m.2^2*hr.2.1 + p.q*ht)
  have hn:n<0:=by rw [he];exact sub_neg_of_lt ((mul_neg_of_pos_of_neg hx (weight_neg h hr)).trans (mul_pos hy (heated h hr)))
  rw [(b.focal h.flat h.pos).1]
  let a:=Reef.Zoom.read p.make m
  have hz:Reef.Base.t a=0:=by change tr p.make m/x=0;rw [h.flat,zero_div]
  have hD:0<d/x^2:=div_pos hd (sq_pos_of_pos hx)
  change Hopf.first (Reef.fieldAt p.q (p.B*y/x) (p.C*(y/x)^2) (d/x^2) (Reef.Base.t a)) Reef.mark<0
  rw [hz,Reef.first hD]
  apply div_neg_of_neg_of_pos _ (Real.sqrt_pos.mpr hD)
  have hv:spin p m=T*x+p.B*y:=by unfold spin T x y Reef.Zoom.H;ring
  have hu:(T+p.B*y/x)*(p.q+(p.C*(y/x)^2+p.B*y/x+p.q-1)/(d/x^2))-T=n/(x*d):=by
    unfold n;rw [hv];field_simp;ring
  exact hu.trans_lt (div_neg_of_neg_of_pos hn (mul_pos hx hd))
end Slope
end Chambers.Rock.Spring