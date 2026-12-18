import HoldCompare261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold
open Chambers.Affine
open Rich (R X D Box)
open Glide (K)
variable (P:Base) (l r t:ℝ) (B:Plane)
def strength:=R P (X P)/(X P-l)^2
def step := (strength P l-P.a)/P.d
def aim:Plane:=(step P l,(P.h+K P*step P l-2*strength P l*l)/P.d)
def center:= P.h/(2*P.a)
def weight:= (Rich.w P r)^2/((Rich.w P r)^2+D P)
def steer:=weight P r • aim P (center P)+(1-weight P r) • aim P r
def gain:=P.a+P.d*B.1+3*(P.b-K P*B.2)
def push:=P+t • E B
theorem growth : (push P t B).first=P.first+t*gain P B+t^2*B.1:=by
  rw [Glide.ell,Glide.ell]
  simp [push,E,gain,Glide.c,K,Base.a,Base.b,Base.h,Base.d];ring
theorem laws (hd:P.d≠0) (he:X P≠l) :
    P.a+P.d*(aim P l).1=strength P l ∧
    -P.h+P.d*(aim P l).2-K P*(aim P l).1= -2*l*strength P l ∧
    P.b-K P*(aim P l).2=l^2*strength P l := by
  have h₁:P.a+P.d*(aim P l).1=strength P l:=by unfold aim step;dsimp;field_simp;ring
  have h₂: -P.h+P.d*(aim P l).2-K P*(aim P l).1= -2*l*strength P l:=by unfold aim;dsimp;field_simp;ring
  refine ⟨h₁,h₂,?_⟩
  have hk:=Rich.X_eq P hd
  have ht:strength P l*(X P-l)^2=R P (X P):=div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr he))
  unfold R at ht
  linear_combination -ht-(X P)^2*h₁-X P*h₂+((aim P l).1*X P+(aim P l).2)*hk
theorem square (hd:P.d≠0) (he:X P≠l) (u:Plane) :
    form P (aim P l) u = strength P l*(axis l u)^2:=by
  obtain ⟨ha,hb,hc⟩:=laws P l hd he
  unfold form SecWeak.D Glide.divF inner axis
  linear_combination u.1^2*ha+u.1*u.2*hb+u.2^2*hc
theorem progress (hd:P.d≠0) (he:X P≠l) (hr:0<R P (X P)) :
    R P (X P)≤(1+(X P)^2)*gain P (aim P l):=by
  obtain ⟨ha,_,hc⟩:=laws P l hd he
  have hs:0<strength P l:=div_pos hr (sq_pos_of_ne_zero (sub_ne_zero.mpr he))
  have hg : gain P (aim P l)=strength P l*(1+3*l^2):= by rw [gain,ha,hc];ring
  have hf : (X P-l)^2≤(1+(X P)^2)*(1+3*l^2):=by
    nlinarith only [sq_nonneg (1+X P*l),sq_nonneg (X P*l),sq_nonneg l]
  have ht:strength P l*(X P-l)^2=R P (X P):=div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr he))
  rw [←ht,hg,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hf hs.le
theorem mix (u v:Plane) (p:Plane) :
    form P (t • u+(1-t) • v) p=t*form P u p+(1-t)*form P v p:=by
  simp [form,inner];ring
theorem blend (u v:Plane) :
    gain P (t • u+(1-t) • v)=t*gain P u+(1-t)*gain P v:=by simp [gain];ring
end Chambers.Sct.Hold