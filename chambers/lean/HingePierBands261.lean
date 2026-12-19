import HingePierTilt261
import CrestOnly261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Affine
open Ore.Gust (Vec raw power)
namespace Pier
variable {f g:Coeff} {m z w u v:Plane} {M N:Matrix2} {p q:Vec} {s t:ℝ}
open FourCycles (Params)
open Ascend.Basin (Mark Area)
open Bautin (model)
open Ascend (vertex omega)
variable {b:Params}
open FourCycles.Oblique (NegativeFrame)
open Trident (Cx Cy)
variable (h:Mark b) (a:NegativeFrame b)

open Rock (neg)
open Rock.Spring.Slope (side bend Ray)
open Rock.Spring.Slope.South (E)
open FourCycles
theorem turning (h:Mark b):Direct (model b) (vertex b):=by
  have hv:vertex b∈b.field.good:=⟨h.zero,by rw [h.weak];linarith [h.positive]⟩
  have hh:0<(jac (model b) (vertex b)).1.2:=by simpa [model,vertex,jac] using h.pos
  exact fun _ hn=>pos_of_mul_pos_right ((Wheel.Wash.focus (f:=model b) hv).sign hn) hh.le
theorem ray:Ray (neg b) a.r:=by
  refine ⟨a.positive,?_,?_⟩
  · dsimp [neg];rw [←a.root];unfold Params.k;ring
  dsimp [neg,Rock.Spring.Slope.beta];have hd:=a.det;unfold Oblique.c at hd;linarith only [hd]
theorem bands (hz:b.field.eval z=0) (hy:0<z.2):
    side (neg b) a.r z=Rock.Spring.Slope.beta (neg b) a.r*Cy a z.2 ∧
    bend (neg b) a.r z= -Rock.Spring.Slope.beta (neg b) a.r*Cx a z.2:=by
  have hf:Rock.Spring.Slope.beta (neg b) a.r*Oblique.f b a.r=(1-b.A)*a.r+b.e:=by
    rw [show Rock.Spring.Slope.beta (neg b) a.r= -Oblique.c b a.r by unfold Rock.Spring.Slope.beta neg Oblique.c;ring,Oblique.f]
    have hu:=a.det.ne
    field_simp
  have hz':=Params.nullcline_of_mark hy hz
  rw [Params.xNull_eq] at hz'
  dsimp only [side,bend,Rock.Spring.Slope.cross,Rock.Spring.Slope.weight,Rock.Spring.Slope.D,Cx,Cy,neg,Rock.Spring.Slope.beta,Params.k] at *
  rw [hz'];dsimp only
  constructor
  · linear_combination hf
  linear_combination -b.q*hf
theorem warm_less {k:ℝ} (hk:E (neg b) k) (hl:k<a.r) (hz:z.1<0) (ht:0≤tr (model b) z) (hq:b.q<0):
    bend (neg b) k z<bend (neg b) a.r z:=by
  let p:=neg b
  have hr:E p a.r:=(ray a).2.1
  have he:bend p a.r z-bend p k z=(a.r-k)*((1-p.q)*tr p.make z-z.1):=by
    change E p k at hk
    unfold E at hr hk
    unfold bend side Rock.Spring.Slope.cross Rock.Spring.Slope.weight Rock.Spring.Slope.D Rock.Spring.Slope.beta
    simp [tr,Offset.Raw.make]
    linear_combination -(1-2*p.q)*z.2*(hr-hk)
  exact sub_pos.mp (he.symm ▸ mul_pos (sub_pos.mpr hl) (sub_pos.mpr (hz.trans_le
    (mul_nonneg (by linarith only [hq]:0≤1-b.q) ht))))

end Pier

end Chambers.Hinge
