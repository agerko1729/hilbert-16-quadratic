import SkiesCoastCup261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast
open Chambers.Affine Trine Chart Wheel
open Arc (P Q σ sig_sq sig_neg cQ cP)
variable {w:Data} (g:Arc w) {f:Coeff}
structure Wind (w:Data) (f:Coeff) where
  dir:Bool
  j:ℝ
  pos:0<j
  move:∀x,vel f x=(σ dir*P w x-j*Q x,σ dir*Q x)
structure Run (f:Coeff) where
  a:ℝ→Plane
  u:ℝ→ℝ
  pos:∀t,0<u t
  run:∀t,HasDerivAt a (u t •vel f (a t)) t
namespace Run
variable (v:Run f) (h:Wind w f)
theorem cont:Continuous v.a:=continuous_iff_continuousAt.mpr fun t=>(v.run t).continuousAt
def of_sphere {z:ℝ→Space} (hz:Trajectory f z) (hp:∀t,0<(z t).2):Run f:=
  ⟨affine ∘ z,fun t=>(z t).2,hp,fun t=>hz.affine_rate (hp t).ne'⟩
theorem dx (t:ℝ):HasDerivAt (fun t=>(v.a t).1) (v.u t*(σ h.dir*P w (v.a t)-h.j*Q (v.a t))) t:=by
  have he:=(v.run t).fst;rw [h.move] at he;exact he
theorem dy (t:ℝ):HasDerivAt (fun t=>(v.a t).2) (v.u t*(σ h.dir*Q (v.a t))) t:=by
  have he:=(v.run t).snd;rw [h.move] at he;exact he
def lift (b:Bool) (x:Plane):=σ h.dir*(w.k*(x.1+g.wing b x.2)+w.D+w.m*x.2)
def slope (b:Bool) (x:Plane):=P w (g.rim b x.2)/Q (g.rim b x.2)
def speed (b:Bool) (x:Plane):=lift g h b x-σ h.dir*x.2*slope g b x
theorem diff (b:Bool) (x:Plane):P w (g.rim b x.2)-P w x=
    (w.k*(x.1+g.wing b x.2)+w.D+w.m*x.2)*(g.wing b x.2-x.1):=by
  unfold P vel hom Arc.rim
  simp only [Prod.fst,Prod.snd,g.h.k_id,g.h.grad,g.h.shear]
  ring
theorem dgap (b:Bool) {t:ℝ} (ha:g.floorY<(v.a t).2):
    HasDerivAt (g.D b ∘v.a)
      (v.u t*(speed g h b (v.a t)*g.D b (v.a t)+h.j*(σ b*Q (v.a t)))) t:=by
  have he:=((g.slope b ha).comp t (v.dy h t)).fun_sub (v.dx h t)
  have hr:Q (g.rim b (v.a t).2)≠0:=right_ne_zero_of_mul (g.face b ha).ne'
  have hg:=diff g b (v.a t)
  let x:=v.a t
  have hv:slope g b x*Q x-P w x=
      (w.k*(x.1+g.wing b x.2)+w.D+w.m*x.2-x.2*slope g b x)*(g.wing b x.2-x.1):=by
    have hj:slope g b x*Q (g.rim b x.2)=P w (g.rim b x.2):=div_mul_cancel₀ _ hr
    change P w (g.rim b x.2)-P w x=_ at hg
    unfold Q Arc.rim at *
    dsimp only [Prod.fst,Prod.snd,x] at *
    linear_combination hj+hg
  apply (he.const_mul (σ b)).congr_deriv
  change σ b*(slope g b x*(v.u t*(σ h.dir*Q x))-v.u t*(σ h.dir*P w x-h.j*Q x))=
    v.u t*(speed g h b x*g.D b x+h.j*(σ b*Q x))
  unfold speed lift Arc.D
  linear_combination (v.u t*σ b*σ h.dir)*hv
end Run
end Chambers.Skies.Median.Coast