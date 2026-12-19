import LagoonSec261
import LagoonMild261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon
variable {P:Base} {A:Matrix2} {u v:Plane}
theorem swirl_cut (hu:vel f u=0) (hv:vel f v=0):swirl f u v= -wedge (v-u) (hom f (v-u) 0):=by
  have he:act (jac f u) (v-u) + hom f (v-u) 0=vel f v-vel f u:=by ext <;>simp [act,jac,vel,hom]<;>ring
  rw [hv,hu,sub_self] at he
  simp [swirl,eq_neg_of_add_eq_zero_left he,wedge];ring
theorem forward (h:Pushes A 0 (s • f) g) (hu:vel f u=0):vel g (act A u)=0:=by
  have he:=h.forward u
  rw [show vel (s • f) u=s • vel f u from smul_hom ..,hu,add_zero,smul_zero,act_zero] at he
  exact he
theorem upper (h:Pushes A 0 (s • f) g) (p:Plane):hom g (act A p) 0=act A (s • hom f p 0):=by
  simpa only [ext_apply,pairH,smul_zero,add_zero,smul_hom] using h.action (p,0)
theorem inj (h:Pushes A 0 (s • f) g):Injective (act A):=by
  intro u v he
  exact h.conjugacy.map.injective (congrArg (fun x:Plane=>x+0) he)
theorem regular (h:Pushes A 0 (s • f) g) (hg:LeadingRegular g):LeadingRegular f:=by
  intro p hp he
  apply hg (act A p) (fun e=>hp (inj h (e.trans (act_zero _).symm)))
  rw [upper h,he,smul_zero,act_zero]
theorem sees (h:Pushes A 0 (s • f) g) (hu:vel f u=0) (hv:vel f v=0):
    swirl g (act A u) (act A v)=determinant A*s*swirl f u v:=by
  rw [swirl_cut (forward h hu) (forward h hv),swirl_cut hu hv,←act_sub,upper h,act_wedge,wedge_scale₂]
  ring
end Lagoon
namespace Sheet
open Lagoon (swirl)
variable (a:Sheet)
def gust (r i:ℝ):=1+a.q-a.q*(r+i)-(1-a.q)*r*i
theorem gust0:a.gust a.u a.v=a.σ 0:=by unfold gust σ B;ring
theorem gust_symm (r i:ℝ):a.gust r i=a.gust i r:=by unfold gust;ring
theorem weak_rest (hx:x∈a.poles) (hn:x≠0):vel (a.F 0) (point x)=0:=by
  rw [a.at_point _ hn,(a.prod_eq _).mpr hx,mul_zero,zero_div];rfl
theorem gust_le (hq:a.q∈Ioo 0 1) (hs:0<s) (ht:x<y):a.gust s y<a.gust s x:=by
  unfold gust
  linarith only [mul_pos (add_pos hq.1 (mul_pos (sub_pos.mpr hq.2) hs)) (sub_pos.mpr ht)]
theorem wake (hx:x∈a.poles) (hy:y∈a.poles) (hn:x≠0) (hm:y≠0)
    (hB:a.B=1+a.q-a.q*(x+y+t)) (hC:a.C=a.q*x*y*t):
    swirl (a.F 0) (point x) (point y)=((x-y)/(x*y))^2*((x-y)*a.gust x y):=by
  rw [Lagoon.swirl_cut (a.weak_rest hx hn) (a.weak_rest hy hm)]
  simp [hom,wedge,F,point,gust,hB,hC];field_simp;ring
end Sheet
end Chambers.Sct.Inlet
