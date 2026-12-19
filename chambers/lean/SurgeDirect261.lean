import SurgeSigns261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
variable {s:Slice} {N T E G:ℝ}
def pick (q:ℝ) (r:Slice) (N T E G:ℝ):Slice:=(T*k q r N,-T*lean q r N+E/(K r-1),G+E/(K r-1))
theorem price (h:Area q C r):changeCost r (pick q r N T E G)=E:=by
  change 4*(T*k q r N)*a r+(K r-1)*(-T*lean q r N+E/(K r-1))=E
  rw [mul_add,mul_div_cancel₀ _ (sub_pos.mpr h.zone).ne']
  linear_combination -T*hold (N:=N) h
theorem push (h:Area q C r):action q C r (pick q r N T E G) m=
    T*action q C r (path q r N) m + (E+G*(m.2-1))*Q q r m:=by
  rw [work,work]
  have hs:=sub_pos.mpr h.zone
  change T*k q r N*core q C r m+((-T*lean q r N+E/(K r-1))*(K r-m.2)+(G+E/(K r-1))*(m.2-1))*Q q r m=
    T*(k q r N*core q C r m+(-lean q r N*(K r-m.2)+0*(m.2-1))*Q q r m)+_
  field_simp;ring
def contact (q C:ℝ) (r:Slice):=pick q r 1 (-1) (D₁ q C r+2*q*b r/K r) (H₁ q C r)
theorem contact_price (h:Area q C r):changeCost r (contact q C r)<0:=by
  rw [contact,price h]
  exact add_neg_of_neg_of_nonpos h.down (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by linarith only [h.hi]) h.zero) h.k.le)
theorem contact_sign (h:Area q C r):Eqv q C r (fun m=>action q C r (contact q C r) m-b r*(m.2-1)^2):=by
  refine blend (act₁ h) (basic h) (-1) (-b r/K r) ?_
  intro z
  unfold effect contact pole
  rw [rem₁ h,push h]
  unfold D₁ H₁
  have hg:=h.k
  field_simp;ring
def wt (r:Slice) (s:ℝ):=(1-s)/a r
def gain (q C:ℝ) (r:Slice) (s:ℝ):= -(1-2*q)-2*q*K r*s-wt r s*D₂ q C r
def supplement (q C:ℝ) (r:Slice) (s:ℝ):= -(1-2*q)-wt r s*H₂ q C r
def tilt (q C:ℝ) (r:Slice) (s:ℝ):=pick q r (K r) (wt r s) (gain q C r s) (supplement q C r s)
def cubic (r:Slice) (s:ℝ) (m:Plane):=(m.2-s)*(m.2-K r)^2
theorem loop_shift (h:Area q C r) (s:ℝ):Eqv q C r (fun m=>action q C r (tilt q C r s) m-cubic r s m):=by
  have hk:=((square h).some.both (basic h).some (-1) (K r*s))
  refine blend (act₂ h) ⟨hk⟩ (wt r s) 1 ?_
  intro z
  unfold effect tilt
  rw [rem₂,push h]
  unfold pole gain supplement wt D₂ H₂ cubic
  have ha:=h.mode
  field_simp;ring
end Chambers.Rock.Surge