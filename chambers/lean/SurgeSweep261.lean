import SurgeMinimum261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
namespace Sweep
open Chambers.Affine
variable {t:ℝ}
abbrev Arc:=Slice×ℝ
variable {u:Arc}
def A (q C t:ℝ):=1+q*C*t^2
def B (q C t:ℝ):=1-q*C*t^2
def turn (q C t:ℝ):Matrix2:=((1,-t*q),(-t*C,1))
def beam (q C t:ℝ):Matrix2:=((A q C t-t,t),(-(1-4*q*C)*t,A q C t+t))
def one (q C:ℝ) (u:Arc):=1+K u.1-u.2*q*e q C u.1
def two (q C:ℝ) (u:Arc):=e q C u.1-u.2*C*(1+K u.1)
def front (q C:ℝ) (u:Arc):=(A q C u.2-u.2)/B q C u.2^2
def back (q C:ℝ) (u:Arc):=u.2/B q C u.2^2
def dx (q C:ℝ) (u:Arc):=front q C u*one q C u
def dy (q C:ℝ) (u:Arc):=front q C u*two q C u
def wx (q C:ℝ) (u:Arc):=back q C u*two q C u
def wy (q C:ℝ) (u:Arc):=back q C u*one q C u
def baseP (q C:ℝ) (u:Arc):=front q C u*j q C u.1-(1-4*q*C)*back q C u*K u.1*clock q
def baseQ (q C:ℝ) (u:Arc):=back q C u*j q C u.1+(front q C u+2*back q C u)*K u.1*clock q
def X (q C:ℝ) (u:Arc):=dx q C u-2*q*wx q C u+wy q C u
def Y (q C:ℝ) (u:Arc):=dy q C u+wx q C u-2*C*wy q C u
def Z (q C:ℝ) (u:Arc):=baseP q C u-dx q C u*wx q C u-dy q C u*wy q C u+
  q*wx q C u^2-wx q C u*wy q C u+C*wy q C u^2
def H (q C:ℝ) (u:Arc):=(1+2*q)*(baseQ q C u-wx q C u*wy q C u)
def Ω (q C:ℝ) (u:Arc):=X q C u^2-4*H q C u
def size (q C:ℝ) (u:Arc):=(X q C u+Real.sqrt (Ω q C u))/(2*H q C u)
def J (q C:ℝ) (u:Arc):=X q C u*size q C u-1
def placed (q C:ℝ) (u:Arc):DoubleParams:=⟨q,C,J q C u,Y q C u*size q C u,Z q C u*size q C u^2⟩
def move (q C:ℝ) (u:Arc):Slice:=data (placed q C u)
structure Clear (q C:ℝ) (u:Arc):Prop where
  nz:0<B q C u.2
  large:0<H q C u
  positive:0<Ω q C u
  height:0<size q C u
  long:1<J q C u
@[simp] theorem startX (q C:ℝ) (r:Slice):X q C (r,0)=1+K r:=by
  simp [X,dx,front,one,A,B,wy,wx,back]
@[simp] theorem startY (q C:ℝ) (r:Slice):Y q C (r,0)=e q C r:=by
  simp [Y,dy,front,two,A,B,wy,wx,back]
@[simp] theorem startZ (q C:ℝ) (r:Slice):Z q C (r,0)=j q C r:=by
  simp [Z,baseP,front,A,B,wy,wx,back]
theorem startH (ha:0<1+2*q):H q C (r,0)=K r:=by
  simp [H,baseQ,front,A,B,wy,wx,back,clock]
  field_simp
theorem start (ha:0<1+2*q) (hk:1<K r):Clear q C (r,0) ∧ size q C (r,0)=1 ∧ placed q C (r,0)=chart q C r:=by
  have hh:Ω q C (r,0)=(K r-1)^2:=by rw [Ω,startX,startH ha];ring
  have hs:size q C (r,0)=1:=by
    rw [size,startX,startH ha,hh,Real.sqrt_sq (sub_nonneg.mpr hk.le)]
    field_simp;ring
  have he:J q C (r,0)=K r:=by simp [J,hs]
  exact ⟨⟨by simp [B],by rw [startH ha];linarith,hh.symm ▸ sq_pos_of_pos (sub_pos.mpr hk),hs.symm ▸ one_pos,he.symm ▸ hk⟩,
    hs,by simp [placed,he,hs,chart]⟩
theorem begin (h:Area q C r):move q C (r,0)=r:=by rw [move,(start h.T h.zone).2.2,encode h.lo h.zone]
theorem Clear.equal (h:Clear q C u):J q C u=H q C u*size q C u^2:=by
  have hn:=h.large
  have he:=Real.sq_sqrt h.positive.le
  unfold J size
  field_simp
  unfold Ω at *
  nlinarith only [he]
end Sweep
end Chambers.Rock.Surge