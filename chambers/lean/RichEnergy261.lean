import RichClear261
open Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Rich.Energy
variable (P:Base)
def A:=1-P.a
def C:=P.h-P.d
def a:=(2*(A P-1)-4*P.b)/3
def b:= -2*P.b
def c:= -2*(C P+P.d)/3
def H:=P.first/4
def W:=(3*a P*A P-2*b P)/4
def T:=b P*C P-3*c P*P.b-H P
def V:= -(b P*A P-2*b P*P.b+3*c P*P.d)/4
def J (z:Plane):=
  let x:=z.1;let y:=z.2
  x^2+y^2+a P*x^3+b P*x*y^2+c P*y^3+W P*x^4+H P*x^3*y+T P*x*y^3+V P*y^4
def R (z:Plane):= H P-H P*z.1+(4*W P*A P+H P*P.d)*z.2
def S (z:Plane):= 2*H P+(4*W P*C P+3*H P*A P-H P*P.b-3*T P)*z.1+(3*H P*C P+3*T P*P.d-4*V P)*z.2
def U (z:Plane):= H P+(T P*A P-3*T P*P.b+4*V P*P.d)*z.1+(T P*C P-4*V P*P.b)*z.2
def slope (z:Plane):=z.1^4*R P z+(z.1*z.2)^2*S P z+z.2^4*U P z
theorem total : 8*H P=3*a P*C P+2*b P*P.d-3*c P+3*(b P*C P-3*c P*P.b) := by
  rw [H,Glide.ell]
  unfold a b c A C Glide.c Glide.K;ring
set_option maxHeartbeats 900000 in
theorem step {z:ℝ→Plane} {t:ℝ} (hz: HasDerivAt z (vel P.W (z t)) t) :
    HasDerivAt (fun u=>J P (z u)) (slope P (z t)) t := by
  let x:=(z t).1
  let y:=(z t).2
  have hx:HasDerivAt (fun u=>(z u).1) (-y+A P*x*y+C P*y^2) t:=by
    have hh:HasDerivAt (fun u=>(z u).1) (vel P.W (z t)).1 t:= hz.fst
    convert! hh using 1
    simp [x,y,A,C,Base.W,SecWeak.S,vel,hom];ring_nf;simp
  have hy:HasDerivAt (fun u=>(z u).2) (x-x^2+P.d*x*y-P.b*y^2) t:=by
    have hh:HasDerivAt (fun u=>(z u).2) (vel P.W (z t)).2 t:= hz.snd
    convert! hh using 1
    simp [x,y,Base.W,SecWeak.S,vel,hom];ring
  have hf:=((hx.pow 2).add (hy.pow 2)).add ((hx.pow 3).const_mul (a P))
  have hf:= (hf.add ((hx.const_mul (b P)).mul (hy.pow 2))).add ((hy.pow 3).const_mul (c P))
  have hf:= (hf.add ((hx.pow 4).const_mul (W P))).add (((hx.pow 3).const_mul (H P)).mul hy)
  have hf:= (hf.add ((hx.const_mul (T P)).mul (hy.pow 3))).add ((hy.pow 4).const_mul (V P))
  convert! hf using 1
  have ht:=total P
  unfold slope R S U
  dsimp only [x,y,Pi.pow_apply,Pi.mul_apply] at *
  unfold W T V a b c at *
  linear_combination (z t).1^2*(z t).2^2*ht
theorem still (hm:P.first<0) : ∀ᶠ x:Base×Plane in 𝓝 (P,0),x.2≠0 → slope x.1 x.2<0 := by
  have hH:H P<0:=div_neg_of_neg_of_pos hm (by norm_num)
  have set (f:Base→Plane→ℝ) (hc:Continuous (fun x:Base×Plane=>f x.1 x.2)) (hh:f P 0<0) :
      ∀ᶠ x:Base×Plane in 𝓝 (P,0), f x.1 x.2<0:=hc.continuousAt.eventually_lt continuousAt_const hh
  have hr:=set R (by unfold R H W a b A Base.first SecWeak.ell Base.a Base.b Base.d Base.h;fun_prop) (by simpa [R] using hH)
  have hs:=set S (by unfold S W V T H a b c A C Base.first SecWeak.ell Base.a Base.b Base.d Base.h;fun_prop)
    (by simp [S];linarith only [hH])
  have hu:=set U (by unfold U V T H b c A C Base.first SecWeak.ell Base.a Base.b Base.d Base.h;fun_prop) (by simpa [U] using hH)
  filter_upwards [hr,hs,hu] with x hr hs hu hn
  unfold slope
  have hq:=mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (x.2.1*x.2.2)) hs.le
  by_cases hz:x.2.1=0
  · have hv:x.2.2≠0 :=fun e=>hn (Prod.ext hz e)
    rw [hz];simp only [zero_pow (by decide : 4≠0),zero_mul,zero_pow two_ne_zero,zero_add]
    exact mul_neg_of_pos_of_neg (by positivity) hu
  exact add_neg_of_neg_of_nonpos (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (by positivity) hr) hq)
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) hu.le)
end Chambers.Sct.Rich.Energy