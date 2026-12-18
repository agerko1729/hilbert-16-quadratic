import SctJetWide261

/-! A polynomial variation for the weak focus at an
    exceptional damping ratio. The orientation chosen
    here has a weak repelling mark and negative saddle
    trace. The velocity points to the earlier parameters. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Glide
open Chambers.Affine
variable (P : Base)
def c := P.h-P.d
def K := P.a+2*P.b-1
def N := P.a-3*P.b-6
def Y := P.a*K P^2-K P*c P*P.d-(P.a+P.b-1)*P.d^2
def H := P.a*(1+P.b)*K P-(K P+1)*c P*P.d
def S := 4*P.a*P.b-P.h^2
def B := 3*K P*((P.a-1)*K P-c P*P.d)-P.d^2*N P

def u := 2*P.a*B P
def t := P.d*B P
def v := 3*K P*(2*P.a*P.b*K P-(P.a+P.b-1)*P.d^2-(2*P.b-1)*c P*P.d)+P.a*P.d^2*N P
def w := 3*K P*(3*P.a*K P*c P-(P.a-1)*(P.a-1-P.b)*P.d-c P*P.d*(3*c P+2*P.d))+
    P.d*N P*(3*P.a*K P-3*c P*P.d-2*P.d^2)
def E : Base := (((u P,v P),(w P+t P,t P)),0)
def s := -3*K P*Y P/H P

theorem ell : P.first=(1+P.b)*P.d-K P*c P := by unfold Base.first SecWeak.ell c K;ring
theorem eq₁ : P.a*t P-P.d*u P/2=0 := by unfold t u;ring
theorem eq₂ : P.b*u P+P.d*w P/3-(3*c P+2*P.d)*t P/3-v P*(P.a-1)=0 := by
  unfold u t v w B K;ring
theorem eq₃ : c P*u P/2+c P*v P-(P.a-1-P.b)*t P/3-K P*w P/3= -P.d*N P*Y P := by
  unfold u t v w B Y K;ring
theorem eq₄ (h : H P≠0) : s P*H P+u P/2+v P=0 := by
  rw [s,div_mul_cancel₀ _ h];unfold u v B Y K;ring

def Dfirst := (1+P.b)*t P+v P*P.d-(u P+2*v P)*c P-K P*w P
def DN := u P-3*v P
def DS := 4*(u P*P.b+P.a*v P)-2*P.h*(w P+t P)
theorem first_law : Dfirst P=15*P.first*Y P := by
  rw [ell];unfold Dfirst u t v w B Y K N;ring

def I (p : Plane) := 1+(P.a-1)*p.1-c P*p.2
def T (p : Plane) := 1-p.1+P.d*p.2
def Q (p : Plane) := p.1*T P p-P.b*p.2^2
def F (p : Plane) : Plane := (-p.2*I P p,Q P p)
def M (p : Plane) : Plane := (p.2*(-u P*p.1+w P*p.2),p.2*(t P*p.1-v P*p.2))
def divF (p : Plane) := P.d*p.1-K P*p.2
theorem force (p : Plane) : vel P.W p=F P p := by
  ext <;> simp [vel,hom,Base.W,SecWeak.S,F,Q,T,I,c] <;> ring
theorem rate (p : Plane) : Cut.changeAt (E P) p=M P p := by
  ext <;> simp [Cut.changeAt,vel,hom,E,M,Base.W,Base.a,Base.b,Base.h,Base.d,SecWeak.S] <;> ring

def g := -(P.a*P.b+2*P.a+2*P.b^2+3*P.b+1)
def m := u P/2-s P*(K P+2)*(P.a-1-P.b)
def n := s P*c P*(K P+2)-(t P+w P)/3
def poly (p : Plane) := s P*(1+(K P+2)*p.1)*(1-p.1)
def tail (p : Plane) := s P*g P+m P*p.1+n P*p.2
def J (p : Plane) := poly P p*T P p+tail P p*p.2^2
def DJ (p r : Plane) := s P*(K P+1-2*(K P+2)*p.1)*r.1*T P p+
    poly P p*(-r.1+P.d*r.2)+(m P*r.1+n P*r.2)*p.2^2+tail P p*2*p.2*r.2
def main (p : Plane) := -s P*P.first*(1-p.1)*p.2^2-P.d*N P*Y P*p.2^4

set_option maxHeartbeats 1600000 in
theorem identity (p : Plane) (h : H P≠0) :
    DJ P p (F P p)-divF P p*J P p+wedge (M P p) (F P p)=main P p := by
  have h₁:=eq₁ P;have h₂:=eq₂ P;have h₃:=eq₃ P;have h₄:=eq₄ P h
  unfold H at h₄
  unfold main DJ J divF M F wedge poly tail Q I T g m n
  rw [ell]
  unfold K at *
  linear_combination p.1^2*p.2^2*h₁+p.1*p.2^3*h₂+p.2^4*h₃-p.2^3*h₄

end Chambers.Sct.Glide
