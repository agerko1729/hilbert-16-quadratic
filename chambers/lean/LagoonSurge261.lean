import LagoonBreak261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Bar.Break
open Cut
variable (a j e:ℝ)
def tail (t:ℝ):=(1-t)^2*((a+1)*t+1)
def tiltC (t w:ℝ):=2*j*a-(2*a+1)*w-e*t*(1-t)^2
def bonus (t w:ℝ):=(1-3*t)*(horiz a j t w)^2-t*(1-t)*χ a t*vert t
def gain (t w:ℝ):=a*j*(a-3)*t^2+e*bonus a j t w
def amount (p:Plane):=gain a j e (u j p) (v j p)
def main (p:Plane):=(1-u j p)*amount a j e p/(1+j^2)
def scalar (t w:ℝ):=tail a t-tiltC a j e t w*horiz a j t w
def Dscore (t w b c:ℝ):=
  -2*(1-t)*b*((a+1)*t+1)+(1-t)^2*(a+1)*b+
  ((2*a+1)*c+e*(1-t)*(1-3*t)*b)*horiz a j t w-
  tiltC a j e t w*(divg a j t w*b-χ a t*c)
def drag (t w:ℝ):= -a^2*j*t^2+2*(a-1)*a*t*w
theorem press (t w:ℝ):
    Dscore a j e t w (horiz a j t w) (vert t)-divg a j t w*scalar a j e t w+
      drag a j t w*vert t=(1-t)*gain a j e t w:=by
  unfold Dscore scalar tail tiltC drag gain bonus horiz χ vert divg;ring
def J (p:Plane):=(scalar a j e (u j p) (v j p)-dj a j*(p.1*U a j p+p.2*Q j p))/(1+j^2)
def DU (p r:Plane):=divg a j (u j p) (v j p)*u j r-χ a (u j p)*v j r
def DQ (p r:Plane):=(1-2*u j p)*u j r
def DJ (p r:Plane):=(Dscore a j e (u j p) (v j p) (u j r) (v j r)-
  dj a j*(r.1*U a j p+p.1*DU a j p r+r.2*Q j p+p.2*DQ j p r))/(1+j^2)
def jet (p:Plane):=back j
  ((1-u j p)*((a+1)*u j p+1)*u j p/den a j p-dj a j*p.2)
  (tiltC a j e (u j p) (v j p)+dj a j*p.1-tail a (u j p)*U a j p/den a j p)
theorem smooth (h:den a j p≠0):ContDiffAt ℝ 1 (jet a j e) p:=by
  have hm:=start j
  unfold jet back den U horiz tiltC tail χ u v at *;fun_prop
theorem jet_id (h:den a j p≠0):wedge (jet a j e p) (Glide.F (P a j) p)=J a j e p:=by
  rw [jet,side,(forward ..).1,(forward ..).2,J]
  congr 1
  unfold scalar
  change _=tail a (u j p)-tiltC a j e (u j p) (v j p)*U a j p-_
  field_simp
  unfold den Q vert tail;ring
theorem peg:jet a j e (1,0)=back j 0 ((a-3)*j):=by
  unfold jet;simp [tiltC,tail,u,v,dj];congr 1;ring
set_option maxHeartbeats 1600000 in
theorem cost (p:Plane):let F:=Glide.F (P a j) p
    (1+j^2)*wedge (changeAt (E a j) p) F-dj a j*
    (F.1*U a j p+p.1*DU a j p F+F.2*Q j p+p.2*DQ j p F-
      Glide.divF (P a j) p*(p.1*U a j p+p.2*Q j p))=drag a j (u j p) (v j p)*Q j p:=by
  dsimp only
  rw [DU,DQ,(forward ..).1,(forward ..).2,trace,motion,←Glide.force,P,speed_tag]
  unfold drag da dj wedge U Q horiz χ vert divg u v;dsimp only;ring
theorem identity (p:Plane):let F:=Glide.F (P a j) p
    DJ a j e p F-Glide.divF (P a j) p*J a j e p+wedge (changeAt (E a j) p) F=main a j e p:=by
  dsimp only
  have h:=cost a j p
  dsimp only at h
  have he:=press a j e (u j p) (v j p)
  unfold DJ J main amount
  rw [(forward ..).1,(forward ..).2,trace]
  rw [trace] at h
  unfold U Q at h ⊢
  field_simp
  linear_combination h+he
end Lagoon.Bar.Break
end Chambers.Sct.Inlet
