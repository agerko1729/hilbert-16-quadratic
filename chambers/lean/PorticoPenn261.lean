import PorticoYolk261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Penn
open Data (a b c d H R P score two)
variable {u z:Data} {r s K J l:ℝ}
lemma binds (hr:r≠0) (hn:r≠t) (ha:P u r=P z r) (hb:P u t=P z t)
    (hc:R u r=R z r) (he:R u t=R z t):u=z:=by
  unfold P at ha hb
  unfold R at hc he
  have hk:b u-b z= -(a u-a z)*(r+t):=by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn);linear_combination ha-hb
  have h₁:a u=a z:=by
    apply mul_left_cancel₀ (pow_ne_zero 3 (sub_ne_zero.mpr hn))
    linear_combination 2*r^2*he-2*t^2*hc+(r^2-t^2)*hk
  have h₂:b u=b z:=by rw [h₁] at hk;linarith only [hk]
  have h₃:c u=c z:=by rw [h₁,h₂] at ha;linarith only [ha]
  have h₄:d u=d z:=by rw [h₁,h₂] at hc;apply mul_left_cancel₀ (pow_ne_zero 2 hr);linear_combination hc
  exact Prod.ext (Prod.ext h₁ h₂) (Prod.ext h₃ h₄)
def A (K J r t:ℝ):= -(2*J*t^2*(1+r^2)+2*K*r^2*t^2+K*t*(r+t)+r^2-t^2)/(r-t)^3
def N (K r t:ℝ):=K*t/(r-t)
def B (K J r t:ℝ):= -A K J r t*(r+t)-N K r t
def D (K J r t:ℝ):= (J*(1+r^2)+2*A K J r t*r+(B K J r t-1)/2)/r^2
def box (K J r t:ℝ):Data:=((A K J r t,B K J r t),(r*(A K J r t*t+N K r t),D K J r t))
def Lock (K J r t:ℝ) (u:Data):=P u r=0 ∧ P u t=K*t ∧ R u r=J*(1+r^2) ∧ R u t= -K*t^2
lemma lock (hr:r≠0) (hnt:r≠t):Lock K J r t (box K J r t):=by
  have h:=sub_ne_zero.mpr hnt
  have hi:N K r t*(r-t)=K*t:=div_mul_cancel₀ _ h
  have hj:A K J r t*(r-t)^3= -(2*J*t^2*(1+r^2)+2*K*r^2*t^2+K*t*(r+t)+r^2-t^2):=div_mul_cancel₀ _ (pow_ne_zero _ h)
  have hk:D K J r t*r^2=J*(1+r^2)+2*A K J r t*r+(B K J r t-1)/2:=div_mul_cancel₀ _ (pow_ne_zero _ hr)
  unfold Lock P R box a b c d
  refine ⟨by unfold B;ring,by unfold B;linear_combination hi,by linear_combination hk,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hr)
  unfold B at hk ⊢
  linear_combination t^2*hk+hj/2+(r+t)*hi/2
lemma Lock.eq (h:Lock K J r t u) (hr:r≠0) (hn:r≠t):box K J r t=u:=by
  obtain ⟨h₁,h₂,h₃,h₄⟩:=lock (J:=J) (K:=K) hr hn
  exact binds hr hn (h₁.trans h.1.symm) (h₂.trans h.2.1.symm) (h₃.trans h.2.2.1.symm) (h₄.trans h.2.2.2.symm)
lemma Lock.zero (h:Lock K J r t u):H u t=0:=by rw [H,h.2.1,h.2.2.2];ring
def W (s t:ℝ):= -s*t*(1+t^2)
def dp (u z:Data) (x y:ℝ):=P z x+(2*a u*x+b u)*y
def dr (u z:Data) (x y:ℝ):=R z x-1/2+(2*d u*x-2*a u)*y
lemma dp_two:dp u (s • two u x y) x (W s x)= -s*(1+x^2)*P u x:=by
  simp [dp,W,P,a,b,c,two];ring
lemma dr_two:dr u (s • two u x y) x (W s x)=s*(2*x*P u x-2*x^2*R u x):=by
  simp [dr,W,P,R,a,b,c,d,two];ring
lemma swap:two u x y=two u y x:=by ext <;>dsimp [two] <;>ring
lemma bolt (ha:0<a u) (hs:0<s):Data.Bolt u (s • two u r t) s t:=by
  have he (p:Plane):Data.cost u (s • two u r t) s p=(s*a u)*(p.1-t*p.2)^2*(p.1-r*p.2)^2:=by
    simp [Data.cost,two,a,b,c,d];ring
  exact ⟨by intro p;rw [he];positivity,Data.axis_two (mul_pos hs ha).ne' he,fun p hp=>by rw [he,hp];ring⟩
end Penn
end Chambers.Portico
