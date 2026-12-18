import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Filter Set Function BoundedContinuousFunction Finset.Nat
open scoped Topology ContDiff BoundedContinuousFunction

noncomputable section
namespace Chambers.Strand
abbrev Seq := ℕ →ᵇ ℝ

/-! In the bounded sequence space, a Cauchy product
    divided by its degree is continuous bilinear. -/
def raw (f g : Seq) (n : ℕ) := ∑ j∈Finset.antidiagonal n,f j.1*g j.2
theorem raw_bound (f g : Seq) (n:ℕ): ‖raw f g n‖≤(n+1)*(‖f‖*‖g‖):=by
  have h : ∀ j:ℕ×ℕ,‖f j.1*g j.2‖≤‖f‖*‖g‖:=fun j=>(norm_mul_le ..).trans
    (mul_le_mul (f.norm_coe_le_norm _) (g.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
  have he := (norm_sum_le (Finset.antidiagonal n) (fun j=>f j.1*g j.2)).trans
    (Finset.sum_le_sum (fun j _=>h j))
  simpa [raw,card_antidiagonal,nsmul_eq_mul] using he
def rate (f g : Seq) : ℕ→ℝ
  | 0=>0
  | n+1=>raw f g n/(n+1)
theorem rated (f g : Seq) (n:ℕ):‖rate f g n‖≤‖f‖*‖g‖:=by
  cases n with
  | zero=> simp [rate,mul_nonneg]
  | succ n=>
    have hp:0<(n:ℝ)+1:=by positivity
    rw [rate,norm_div,Real.norm_eq_abs ((n:ℝ)+1),abs_of_pos hp,div_le_iff₀ hp,mul_comm]
    exact raw_bound ..
def stream (f g:Seq) : Seq:=ofNormedAddCommGroupDiscrete _ _ (rated f g)
@[simp] theorem stream_app (f g : Seq) (n:ℕ):stream f g n=rate f g n:=rfl
def calcLin : Seq→ₗ[ℝ] Seq→ₗ[ℝ] Seq:=by
  refine LinearMap.mk₂ ℝ stream ?_ ?_ ?_ ?_
  · intro f g h
    ext n;cases n <;>simp [rate,raw,add_mul,Finset.sum_add_distrib,add_div]
  · intro c f h
    ext n;cases n <;>simp [rate,raw,mul_assoc,←Finset.mul_sum,mul_div_assoc]
  · intro f g h
    ext n;cases n <;>simp [rate,raw,mul_add,Finset.sum_add_distrib,add_div]
  · intro c f h
    ext n;cases n <;>simp [rate,raw,mul_left_comm _ c,←Finset.mul_sum,mul_div_assoc]
def avg : Seq→L[ℝ] Seq→L[ℝ] Seq:=calcLin.mkContinuous₂ 1 (by
  intro f g
  rw [one_mul]
  exact (BoundedContinuousFunction.norm_le (by positivity)).mpr (rated f g))
@[simp] theorem avg_zero (f g:Seq):avg f g 0=0:=rfl
theorem avg_succ (f g:Seq) (n:ℕ):avg f g (n+1)=raw f g n/(n+1):=rfl
end Chambers.Strand
