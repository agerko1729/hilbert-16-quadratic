import StrandODE261
import AffineZeros261
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A diagonal frame normalized by ordinate
    at a saddle transverse to horizontal lines. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Strand
open Chambers.Affine
variable {M:Matrix2}
def disc (M:Matrix2):=trace M^2-4*determinant M
def rateP (M:Matrix2):=(trace M+Real.sqrt (disc M))/2
def rateN (M:Matrix2):=(trace M-Real.sqrt (disc M))/2
def axis (M:Matrix2) (r:ℝ):Plane:=((r-M.2.2)/M.1.2,1)
def basis (M:Matrix2):Matrix2:=(axis M (rateP M),axis M (rateN M))
def Good (M:Matrix2):=determinant M<0 ∧ M.1.2≠0
namespace Good
variable (h:Good M)
include h
theorem pos : 0<disc M:=by unfold disc;linarith [sq_nonneg (trace M),h.1]
theorem above : 0<rateP M:=by
  unfold rateP
  have hz:=Real.sq_sqrt h.pos.le
  rw [show disc M=trace M^2-4*determinant M from rfl] at hz ⊢
  nlinarith only [hz,Real.sqrt_nonneg (trace M^2-4*determinant M),h.1]
theorem below : rateN M<0:=by
  unfold rateN
  have hz:=Real.sq_sqrt h.pos.le
  rw [show disc M=trace M^2-4*determinant M from rfl] at hz ⊢
  nlinarith only [hz,Real.sqrt_nonneg (trace M^2-4*determinant M),h.1]
theorem free:determinant (basis M)≠0:=by
  have hp:=h.above
  have hn:=h.below
  unfold determinant wedge basis axis
  simp only [one_mul,mul_one,sub_ne_zero]
  intro he
  have ht:=(div_left_inj' h.2).mp he
  linarith
theorem acts {r:ℝ} (hr:r^2=trace M*r-determinant M):act M (axis M r)=r • axis M r:=by
  unfold trace determinant wedge at hr
  have hn:=h.2
  ext <;>simp [act,axis] <;>field_simp <;> nlinarith only [hr]
theorem first : act M (basis M).1=rateP M • (basis M).1:=by
  apply h.acts
  have he:=Real.sq_sqrt h.pos.le
  unfold rateP disc at *
  nlinarith only [he]
theorem second : act M (basis M).2=rateN M • (basis M).2:=by
  apply h.acts
  have he:=Real.sq_sqrt h.pos.le
  unfold rateN disc at *
  nlinarith only [he]
theorem frame (z:Plane) : act M (act (basis M) z)=act (basis M) (rateP M*z.1,rateN M*z.2):=by
  rw [←act_comp]
  unfold compose
  rw [h.first,h.second]
  ext <;>simp [act] <;>ring
theorem analyticP:AnalyticAt ℝ rateP M:=by
  have he:=h.pos.ne'
  apply ContDiffAt.analyticAt
  unfold rateP disc trace determinant wedge at *
  fun_prop (disch:=assumption)
theorem analyticN:AnalyticAt ℝ rateN M:=by
  have he:=h.pos.ne'
  apply ContDiffAt.analyticAt
  unfold rateN disc trace determinant wedge at *
  fun_prop (disch:=assumption)
theorem analytic:AnalyticAt ℝ basis M:=by
  have h₁:=h.analyticP.contDiffAt (n:=ω)
  have h₂:=h.analyticN.contDiffAt (n:=ω)
  have hn:=h.2
  apply ContDiffAt.analyticAt
  unfold basis axis
  fun_prop (disch:=assumption)
theorem near:∀ᶠ z in 𝓝 M,Good z:=by
  have ht:Continuous determinant:=by unfold determinant wedge;fun_prop
  exact (ht.continuousAt.eventually_lt_const h.1).and (continuousAt_fst.snd.eventually_ne h.2)
end Good
end Chambers.Strand
