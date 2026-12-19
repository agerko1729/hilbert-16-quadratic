import LagoonHarbor261

/-! At infinite passive spacing the shear coordinates
    u=x-jy, v=y+jx have vertical velocity u(1-u).
    The common leading zero lies outside the trapping cone. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Bar.Break
open Cut
variable (a j:ℝ)
def P:=tag a j ((1+a)*j)
def da:= -2*(a-1)*a
def dj:=(a-2)*j
def E:Base:=(((da a,-2*a*j^2),(-2*a^2*j,(-a^2+a-2)*j)),0)
def u (p:Plane):=p.1-j*p.2
def v (p:Plane):=p.2+j*p.1
def back (t w:ℝ):Plane:=((t+j*w)/(1+j^2),(w-j*t)/(1+j^2))
def χ (t:ℝ):=1+(a-1)*t
def horiz (t w:ℝ):=a*j*t^2-χ a t*w
def vert (t:ℝ):=t*(1-t)
def divg (t w:ℝ):=2*a*j*t-(a-1)*w
def U (p:Plane):=horiz a j (u j p) (v j p)
def Q (p:Plane):=vert (u j p)
def den (p:Plane):=(u j p)^2+(U a j p)^2
theorem start:(1+j^2)≠0:=by positivity
theorem side (t w:ℝ) (p:Plane):wedge (back j t w) p=(t*v j p-w*u j p)/(1+j^2):=by
  unfold wedge back v u;dsimp only;ring
theorem forward (p:Plane):u j (Glide.F (P a j) p)=U a j p ∧ v j (Glide.F (P a j) p)=Q j p:=by
  rw [←Glide.force,P,speed_tag]
  unfold U Q horiz vert χ u v;constructor <;> dsimp only <;>ring
theorem trace (p:Plane):Glide.divF (P a j) p=divg a j (u j p) (v j p):=by
  unfold Glide.divF Glide.K P tag Base.a Base.b Base.d divg u v;dsimp only;ring
theorem motion (p:Plane):changeAt (E a j) p=
    (p.2*(-da a*p.1+(-a^2-a+2)*j*p.2),p.2*((-a^2+a-2)*j*p.1+2*a*j^2*p.2)):=by
  ext <;>simp [changeAt,vel,hom,E,Base.W,Base.a,Base.b,Base.h,Base.d,SecWeak.S] <;>ring
theorem den_free (h:p≠0):den a j p≠0:=by
  intro he
  have hx:u j p=0:=by unfold den at he;nlinarith only [he,sq_nonneg (U a j p)]
  have hw:v j p=0:=by simpa [den,U,horiz,χ,hx] using he
  apply h
  unfold u at hx;unfold v at hw
  have hz:(1+j^2)*p.2=0:=by linear_combination hw-j*hx
  have hh: p.2=0:=(mul_eq_zero.mp hz).resolve_left (start j)
  exact Prod.ext (by simpa [hh] using hx) hh
variable {a j}
theorem endpoint (ha:1<a) (hj:0<j):(rail a j 0).base=P a j:=by
  rw [(Span.zero ha hj).form,show drift a j 0=(1+a)*j by simp [drift,tilt];ring];rfl
theorem zone (ha:0<a) (hj:0<j):lo (P a j)<j ∧ j<hi (P a j):=by
  obtain ⟨_,_,hl,_,hv,hw⟩:=colors (P:=P a j) ha
  change _=(1+a)*j at hv
  exact ⟨hl.trans hj,by linarith only [hl,hv,mul_pos ha hj]⟩
theorem high (ha:0<a) (hj:0<j):Hold.Coast.High (P a j):=by
  apply Hold.Coast.confines (t:= -j)
  intro z hz he hc
  have h:Hold.line (-j) (hom (P a j).W z.1 z.2)=(u j z.1)^2:=by
    simp [he,Hold.line,hom,P,tag,Base.a,Base.b,Base.h,Base.d,Base.W,SecWeak.S,u];ring
  rw [h];apply pow_ne_zero
  intro hr
  have hs:=zone ha hj
  unfold Hold.Coast.canopy at hc
  unfold u at hr
  have hv:z.1.2=0:=by
    rcases lt_trichotomy z.1.2 0 with hl|hl|hl
    · linarith only [mul_lt_mul_of_neg_right hs.2 hl,he,hr,hc.2]
    · exact hl
    linarith only [mul_lt_mul_of_pos_right hs.1 hl,he,hr,hc.1]
  have hw:z.1.1=0:=by simpa [hv] using hr
  have ht:=hz.1;simp [hv,hw,he] at ht
theorem air (ha:3<a) (hj:0<j):Hold.Coast.Air (P a j):=by
  have hv:0<a:=by linarith only [ha]
  have hs:length a j ((1+a)*j)=0:=sub_self _
  refine ⟨high hv hj,?_,hv,mul_pos (by positivity) hj,parted_tag hv ?_⟩
  · rw [P,sign_tag,hs,mul_zero,sub_zero];exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr ha)) (by positivity)
  rw [hs,mul_zero];positivity
end Lagoon.Bar.Break
end Chambers.Sct.Inlet
