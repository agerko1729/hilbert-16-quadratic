import StrandSum261

/-! The coefficient equations for an invariant
    saddle branch are analytic in the amplitude
    and all coefficients of the normal field. -/
open Filter Set Function BoundedContinuousFunction
open scoped Topology ContDiff BoundedContinuousFunction
noncomputable section
namespace Chambers.Strand

abbrev Normal:= ℝ × Quad × Quad
abbrev Mark:= Normal × ℝ
def star : Seq:=ofNormedAddCommGroupDiscrete (fun n:ℕ=>if n=0 then 2 else 0) 2 (by
  intro n;split <;>norm_num)
@[simp] theorem star_zero:star 0=2:=rfl
@[simp] theorem star_succ (n:ℕ):star (n+1)=0:=rfl
@[simp] theorem read_star:read star=1:=by
  change (∑' n,term star n)=1
  rw [(term_sum star).tsum_eq_zero_add]
  norm_num [term,weight]
def den (m:ℝ) (b:Bool) : ℕ→ℝ
  | 0=>0
  | n+1=>(if b then (n:ℝ)+1 else 1)/((n:ℝ)+2+|m|)
def divisor (m:ℝ) (b:Bool) :Seq:=ofNormedAddCommGroupDiscrete (den m b) 1 (by
  intro n;cases n with
  | zero=>norm_num [den]
  | succ n=>
    have hp:0<(n:ℝ)+2+|m|:=by positivity
    have hz:0≤den m b (n+1):=by unfold den;split <;>positivity
    rw [Real.norm_eq_abs,abs_of_nonneg hz,den,div_le_one hp]
    split <;>linarith [abs_nonneg m])
@[simp] theorem divisor_zero (m:ℝ) (b:Bool):divisor m b 0=0:=rfl
theorem divisor_succ (m:ℝ) (b:Bool) (n:ℕ):divisor m b (n+1)=
    (if b then (n:ℝ)+1 else 1)/(n+2+|m|):=rfl
def duo (b:Quad) (p:Bi):Seq:=b.1 • avg p.1 p.1+b.2.1 • avg p.1 p.2+b.2.2 • avg p.2 p.2
@[simp] theorem duo_zero (b:Quad) (p:Bi):duo b p 0=0:=by simp [duo]
theorem duo_succ (b:Quad) (p:Bi) (n:ℕ):duo b p (n+1)=multi b p n/(n+1):=by
  simp [duo,multi,avg_succ,mul_div_assoc,add_div]
def response (m:ℝ) (v:Mark) (w:Bi) : Bi :=
  (v.2 • duo v.1.2.1 w,divisor m true * (v.2 • duo v.1.2.2 w)+(m-v.1.1) • (divisor m false * w.2))
def solve (p:Normal) (z:Mark×Bi):=z.2-response p.1 z.1 z.2
@[simp] theorem solve_start (p:Normal) (w:Bi):solve p ((p,0),w)=w:=by
  simp [solve,response,show ((0,0):Bi)=0 from rfl]
theorem solve_smooth (p:Normal):ContDiff ℝ ω (solve p):=by
  unfold solve response duo;fun_prop
theorem implicit_coeff (p:Normal):∃ h:Mark→Bi,AnalyticAt ℝ h (p,0) ∧
    ∀ᶠ v in 𝓝 (p,0),solve p (v,h v)=(star,0):=by
  let x:Bi:=(star,0)
  let v:Mark:=(p,0)
  have hc : ContDiffAt ℝ ω (solve p) (v,x):=(solve_smooth p).contDiffAt
  have hn : (ω : WithTop ℕ∞)≠0:=by simp
  have hi:(fderiv ℝ (solve p) (v,x) ∘L .inr ℝ Mark Bi).IsInvertible:=by
    have hz:HasFDerivAt (fun z:Bi=>(v,z)) (ContinuousLinearMap.inr ℝ Mark Bi) x:=
      (hasFDerivAt_const v x).prodMk (hasFDerivAt_id x)
    have ha:=(hc.differentiableAt hn).hasFDerivAt.comp x hz
    have hb : (solve p ∘ fun z:Bi=>(v,z))=id:=funext fun _=>solve_start ..
    rw [hb] at ha
    exact ⟨.refl ℝ _,(ha.unique (hasFDerivAt_id x)).symm⟩
  refine ⟨hc.implicitFunction hn hi,(hc.contDiffAt_implicitFunction hn hi).analyticAt,?_⟩
  filter_upwards [hc.eventually_apply_implicitFunction hn hi] with z hz
  simpa only [v,solve_start] using hz
end Chambers.Strand
