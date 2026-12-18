import SkiesSecant261

/-! A comparison after normalizing either extreme mark to (1,-1).
The divided difference extends to a step of length zero. -/
open Set Function
noncomputable section
namespace Chambers.Skies.TiltStep
abbrev Par := (ℝ×ℝ×ℝ)×(ℝ×ℝ×ℝ)
variable (r : Par)
def k := r.1.1
def p := r.1.2.1
def F := r.1.2.2
def l := r.2.1
def C := r.2.2.1
def m := r.2.2.2
def L := l r-1
def D := k r*p r+F r
def pn := (l r)^2*p r
def Fn := l r*(F r+L r*m r)
def E := k r*pn r+Fn r
def a := -l r*(k r*p r+m r)/E r
def j := (k r-C r)/E r
def alpha := 1+L r*a r
def beta := L r*j r
def t (u z : ℝ) := a r*z+j r*u
def P (u z R Q : ℝ) := k r*(u+p r*z)*R+F r*Q
def dt (u z : ℝ) := (l r+1)*p r*z+pn r*t r u z
def inc (u z R T Q V : ℝ) :=
  k r*(dt r u z*(R+L r*T)+(u+p r*z)*T)+Fn r*V+(F r+l r*m r)*Q
def score (u z R T Q V : ℝ) :=
  let H := P r u z R Q
  let J := inc r u z R T Q V
  (a r*Q+j r*H)*(H+L r*J)+Q*J-H*V

theorem diff (u z R T Q V : ℝ) :
    k r*(u+pn r*(z+L r*t r u z))*(R+L r*T)+Fn r*(Q+L r*V)=
    P r u z R Q+L r*inc r u z R T Q V := by
  unfold P inc dt Fn pn L;ring

theorem rot (u z R T Q V : ℝ) :
    (alpha r*Q+beta r*P r u z R Q)*(k r*(u+pn r*(z+L r*t r u z))*(R+L r*T)+Fn r*(Q+L r*V))-
      P r u z R Q*(Q+L r*V)=L r*score r u z R T Q V := by
  rw [diff];unfold score alpha beta;ring

theorem scale (u z R T Q V e : ℝ) :
    score r u z (e*R) (e*T) (e*Q) (e*V)=e^2*score r u z R T Q V := by
  have hp : P r u z (e*R) (e*Q)=e*P r u z R Q := by unfold P;ring
  have hi : inc r u z (e*R) (e*T) (e*Q) (e*V)=e*inc r u z R T Q V := by unfold inc;ring
  unfold score;rw [hp,hi];ring

theorem stretch (u z R T Q V e : ℝ) :
    score r (e*u) (e*z) R T (e*Q) (e*V)=e^2*score r u z R T Q V := by
  have hp : P r (e*u) (e*z) R (e*Q)=e*P r u z R Q := by unfold P;ring
  have hi : inc r (e*u) (e*z) R T (e*Q) (e*V)=e*inc r u z R T Q V := by
    unfold inc dt t;ring
  unfold score;rw [hp,hi];ring

theorem apos (hD : 0<D r) (hE : 0<E r) (hl : 0<l r) : 0<alpha r := by
  have hi : alpha r=l r*D r/E r := by
    unfold alpha a;field_simp [hE.ne'];unfold E pn Fn D L;ring
  rw [hi];exact div_pos (mul_pos hl hD) hE

def H (x s u z : ℝ) := P r u z x (x*z-s*u)
def pen (x s : ℝ) := C r*x+l r*m r*s
def base (x s u z : ℝ) := score r u z x 0 (x*z-s*u) (x*t r u z)

theorem H_id (x s u z : ℝ) : H r x s u z=k r*(x+p r*s)*u+D r*(x*z-s*u) := by unfold H P D;ring
theorem pen_id (hE : E r≠0) (x s u z : ℝ) :
    inc r u z x 0 (x*z-s*u) (x*t r u z)=H r x s u z-pen r x s*u := by
  have he : E r*t r u z= -l r*(k r*p r+m r)*z+(k r-C r)*u := by
    unfold t a j;field_simp
  unfold E at he
  unfold inc H P dt pen
  linear_combination x*he

theorem form (hE : E r≠0) (x s u z : ℝ) :
    E r*base r x s u z=
    (k r+1-C r)*H r x s u z*(l r*H r x s u z-L r*pen r x s*u)-
    k r*(l r+1)*x*H r x s u z*u+l r*k r*(x+p r*s)*pen r x s*u^2 := by
  have hp := H_id r x s u z
  unfold base score
  rw [pen_id _ hE,←H]
  dsimp only
  unfold t a j
  field_simp
  unfold E pn Fn L pen D at *
  linear_combination -l r*(H r x s u z-(C r*x+l r*m r*s)*u)*hp
end Chambers.Skies.TiltStep