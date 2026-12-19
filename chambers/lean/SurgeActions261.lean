import SurgeYaw261
import SurgeScale261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
variable {N M:ℝ}
def τ (q:ℝ) (r:Slice) (N:ℝ):=((1+q)*N-q)/(K r-1)
def k (q:ℝ) (r:Slice) (N:ℝ):=(1+K r)*τ q r N-q
def lean (q:ℝ) (r:Slice) (N:ℝ):=4*k q r N*a r/(K r-1)
def path (q:ℝ) (r:Slice) (N:ℝ):Slice:=(k q r N,-lean q r N,0)
def H (q C:ℝ) (r:Slice) (N:ℝ):=L q C+τ q r N*(a r-b r)+lean q r N
def D (q C:ℝ) (r:Slice) (N M:ℝ):=J q C r N M+(a r+2*K r*lift q)*k q r N+(1-2*q)*C-
  τ q r N*(2*j q C r+e q C r)-4*k q r N*a r
def effect (q C:ℝ) (r:Slice) (N M:ℝ) (m:Plane):=action q C r (path q r N) m-
  (D q C r N M+H q C r N*(m.2-1))*Q q r m+remn q C r N M*m.2*(m.2-N)
theorem hold (h:Area q C r):lean q r N*(K r-1)=4*k q r N*a r:=
  div_mul_cancel₀ _ (sub_pos.mpr h.zone).ne'
theorem skip (h:Area q C r):τ q r N*(K r-1)=(1+q)*N-q:=
  div_mul_cancel₀ _ (sub_pos.mpr h.zone).ne'
theorem stay (h:Area q C r):changeCost r (path q r N)=0:=by
  change 4*k q r N*a r+(K r-1)* - lean q r N=0
  linarith only [hold (N:=N) h]
theorem adjust (h:Area q C r):
    remY q C r N M m+τ q r N*scale q C r m=effect q C r N M m:=by
  unfold effect
  rw [work]
  simp only [show K (path q r N)=k q r N from rfl,show a (path q r N)= -lean q r N from rfl,
    show b (path q r N)=0 from rfl]
  unfold remY yaw scale core D H
  rw [←hold (N:=N) h]
  unfold e L k
  linear_combination -clock q*P q C r m * skip (N:=N) h
theorem act (h:Area q C r) (hk:K r=M*N) (hd:1+K r=M+N):Eqv q C r (effect q C r N M):=by
  refine blend (fullY h hk hd) basis 1 (τ q r N) (fun z=>?_)
  rw [one_mul,adjust h]
theorem act₁ (h:Area q C r):Eqv q C r (effect q C r 1 (K r)):=act h (mul_one _).symm (add_comm ..)
theorem act₂ (h:Area q C r):Eqv q C r (effect q C r (K r) 1):=act h (one_mul _).symm rfl
theorem rem₁ (h:Area q C r):remn q C r 1 (K r)=b r*(K r-1)/K r:=by
  have he:=h.k
  unfold remn lam j e;field_simp;ring
theorem rem₂:remn q C r (K r) 1=a r*(K r-1):=by unfold remn lam j e;ring
end Chambers.Rock.Surge