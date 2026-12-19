import LagunaRink261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Bar.Break.Vary
open Cut
variable (a j k' e:ℝ)
def drive:Base:=(((da a,-2*a*j^2-2*a*j*k'),(-2*a^2*j-2*a*k',(-a^2+a-2)*j-(1+a)*k')),0)
theorem motion (p:Plane):changeAt (drive a j k') p=
    (p.2*(-da a*p.1+((-a^2-a+2)*j-(a-1)*k')*p.2),p.2*(((-a^2+a-2)*j-(1+a)*k')*p.1+(2*a*j^2+2*a*j*k')*p.2)):=by
  ext <;>simp [changeAt,vel,hom,drive,Base.W,Base.a,Base.b,Base.h,Base.d,SecWeak.S] <;>ring
def shift (t w:ℝ):=drag a j t w-k'*a*t^2
def gain (t w:ℝ):=a*((a-3)*j-k'*t)*t^2+e*bonus a j t w
def amount (p:Plane):=gain a j k' e (u j p) (v j p)
def main (p:Plane):=(1-u j p)*amount a j k' e p/(1+j^2)
theorem press (t w:ℝ):
    Dscore a j e t w (horiz a j t w) (vert t)-divg a j t w*scalar a j e t w+
      shift a j k' t w*vert t=(1-t)*gain a j k' e t w:=by
  have h:=Break.press a j e t w
  unfold shift gain vert Break.gain at *;linear_combination h
def J (p:Plane):=(scalar a j e (u j p) (v j p)-(dj a j-k')*(p.1*U a j p+p.2*Q j p))/(1+j^2)
def DJ (p r:Plane):=(Dscore a j e (u j p) (v j p) (u j r) (v j r)-
  (dj a j-k')*(r.1*U a j p+p.1*DU a j p r+r.2*Q j p+p.2*DQ j p r))/(1+j^2)
def jet (p:Plane):=back j
  ((1-u j p)*((a+1)*u j p+1)*u j p/den a j p-(dj a j-k')*p.2)
  (tiltC a j e (u j p) (v j p)+(dj a j-k')*p.1-tail a (u j p)*U a j p/den a j p)
theorem smooth (h:den a j p≠0):ContDiffAt ℝ 1 (jet a j k' e) p:=by
  have hm:=start j
  unfold jet back den U horiz tiltC tail χ u v at *;fun_prop
theorem jet_id (h:den a j p≠0):wedge (jet a j k' e p) (Glide.F (P a j) p)=J a j k' e p:=by
  rw [jet,side,(forward ..).1,(forward ..).2,J]
  congr 1
  unfold scalar
  change _=tail a (u j p)-tiltC a j e (u j p) (v j p)*U a j p-_
  field_simp
  unfold den Q vert tail;ring
theorem peg:jet a j k' e (1,0)=back j 0 ((a-3)*j-k'):=by
  unfold jet;simp [tiltC,tail,u,v,dj];congr 1;ring
set_option maxHeartbeats 1600000 in
theorem cost (p:Plane):let F:=Glide.F (P a j) p
    (1+j^2)*wedge (changeAt (drive a j k') p) F-(dj a j-k')*
    (F.1*U a j p+p.1*DU a j p F+F.2*Q j p+p.2*DQ j p F-
      Glide.divF (P a j) p*(p.1*U a j p+p.2*Q j p))=shift a j k' (u j p) (v j p)*Q j p:=by
  dsimp only
  rw [DU,DQ,(forward ..).1,(forward ..).2,trace,motion,←Glide.force,P,speed_tag]
  unfold shift drag da dj wedge U Q horiz χ vert divg u v;dsimp only;ring
theorem identity (p:Plane):let F:=Glide.F (P a j) p
    DJ a j k' e p F-Glide.divF (P a j) p*J a j k' e p+wedge (changeAt (drive a j k') p) F=main a j k' e p:=by
  dsimp only
  have h:=cost a j k' p
  dsimp only at h
  have he:=press a j k' e (u j p) (v j p)
  unfold DJ J main amount
  rw [(forward ..).1,(forward ..).2,trace]
  rw [trace] at h
  unfold U Q at h ⊢
  field_simp
  linear_combination h+he
end Lagoon.Bar.Break.Vary
end Chambers.Sct.Inlet
