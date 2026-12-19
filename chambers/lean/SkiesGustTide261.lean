import SkiesGustBasis261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave.Tide
open Chambers.Affine Trine Wheel
variable {p C s h z u:ℝ} {x y:Box}
def J (x y:Box) (z:ℝ):=Real.sqrt ((c y+z)/(c x+z))
def J' (x y:Box) (z:ℝ):=(1-J x y z^2)/(2*J x y z*(c x+z))
def shift (p:ℝ) (x:Box) (s:ℝ):=r p*(t p x-1)+s
def K (p:ℝ) (x y:Box) (z:ℝ):=r p*(1-z-t p x)+k p*(J x y z+1)*(c x+z)
def compare (p:ℝ) (x y:Box) (s h z u:ℝ):=J x y z*(d p x z+s)-(d p y z+h)-(1+z)*J' x y z*u
structure Twin (p:ℝ) (x y:Box):Prop where
  old:Base p x
  now:Base p y
  same:a x=a y
  floor:b x=b y
theorem shear (hc:0<C) (hx:Base p x):(F p C x s).m=C^2*shift p x s:=by
  rw [F,Gust.at_m,Echo.shear hx C]
  have hv:rate (data p C x)=0:=by rw [rate,←(hx.roots hc).tq,hx.weak hc,mul_zero]
  rw [hv];unfold shift;ring
theorem trace (hc:0<C) (hx:Base p x):tr (F p C x s).f (F p C x s).q=C*s:=by
  apply mul_left_cancel₀ hc.ne'
  have hv:=at_rate (hx.roots hc) (C^2*s)
  change C*tr (F p C x s).f (F p C x s).q=C^2*s at hv
  rw [hv];ring
theorem disc (hc:0<C) (hx:Base p x):det (F p C x s).f (F p C x s).q=C^2*k p*V x:=by
  apply mul_left_cancel₀ (pow_ne_zero 2 hc.ne')
  have hv:=(hx.ready hc s).dq
  change C^2*det (F p C x s).f (F p C x s).q=k p*C*(C+C*a x-C)*(C+C*b x-C)*(C+C*(c x-1)) at hv
  rw [hv];unfold V;ring
namespace Twin
variable (v:Twin p x y)
include v
theorem cell (hz: -1≤z):0<c x+z:=by linarith only [hz,v.old.side]
theorem symm:Twin p y x:=⟨v.now,v.old,v.same.symm,v.floor.symm⟩
theorem pos (hz: -1≤z):0<J x y z:=Real.sqrt_pos.mpr (div_pos (v.symm.cell hz) (v.cell hz))
theorem sq (hz: -1≤z):J x y z^2*(c x+z)=c y+z:=by
  rw [J,Real.sq_sqrt (div_pos (v.symm.cell hz) (v.cell hz)).le,div_mul_cancel₀ _ (v.cell hz).ne']
theorem deriv (hz: -1≤z):HasDerivAt (J x y) (J' x y z) z:=by
  have hf:=hasDerivAt_id' z
  have hh:HasDerivAt (fun u=>(c y+u)/(c x+u)) _ z:=(hf.const_add (c y)).div (hf.const_add (c x)) (v.cell hz).ne'
  apply (hh.sqrt (div_pos (v.symm.cell hz) (v.cell hz)).ne').congr_deriv
  change _/(2*J x y z)=_
  unfold J'
  field_simp [(v.pos hz).ne',(v.cell hz).ne']
  linarith only [v.sq hz]
theorem force (hz: -1≤z):f p y z=J x y z^2*f p x z:=by
  unfold f G
  rw [←v.same,←v.floor,←v.sq hz];ring
theorem speed:r p*t p y-r p*t p x=k p*(c y-c x):=by
  rw [v.old.aligned,v.now.aligned];unfold T;rw [v.same,v.floor];ring
theorem ident (hz: -1≤z):compare p x y s h z u=
    J x y z*shift p x s-shift p y h+(1+z)*(J x y z-1)*
      (K p x y z+(1+J x y z)*u/(2*J x y z*(c x+z))):=by
  have he: -J' x y z=(J x y z-1)*(1+J x y z)/(2*J x y z*(c x+z)):=by unfold J';ring
  rw [compare,show J' x y z= -((J x y z-1)*(1+J x y z)/(2*J x y z*(c x+z))) by rw [←he,neg_neg]]
  unfold K d shift
  linear_combination (1+z)*v.speed-(1+z)*k p*(v.sq hz)
theorem simple:K p x y z=2*k p-1+k p*(a x+b x)-(k p+1)*z+k p*(J x y z*(c x+z)):=by
  have he:=v.old.aligned;unfold T k r at he
  unfold K k r;linear_combination -he
end Twin
end Chambers.Skies.Median.Coast.Wave.Tide