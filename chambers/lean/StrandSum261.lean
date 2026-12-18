import StrandAverage261

/-! Evaluation at one half is bounded linear. -/
open Filter Set Function BoundedContinuousFunction
open scoped Topology ContDiff BoundedContinuousFunction
noncomputable section
namespace Chambers.Strand

def weight (n:ℕ):ℝ:=(1/2)^(n+1)
theorem weight_pos (n:ℕ):0<weight n:=by unfold weight;positivity
theorem weight_sum : Summable weight:=by
  have h:=summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖<1)
  unfold weight
  simpa only [pow_succ] using h.mul_right (1/2)
def term (f:Seq) (n:ℕ):=weight n*f n
theorem low (f:Seq) (n:ℕ):‖term f n‖≤weight n*‖f‖:=by
  rw [term,norm_mul,Real.norm_eq_abs (weight n),abs_of_pos (weight_pos n)]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm n) (weight_pos n).le
theorem norm_sum (f:Seq):Summable (fun n=>‖term f n‖):=
  Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (low f) (weight_sum.mul_right ‖f‖)
theorem term_sum (f:Seq):Summable (term f):=(norm_sum f).of_norm

def readLin:Seq→ₗ[ℝ] ℝ where
  toFun f:=∑' n,term f n
  map_add' f g:=by
    rw [←(term_sum f).tsum_add (term_sum g)]
    exact tsum_congr fun _=>by simp [term,mul_add]
  map_smul' c f:=by
    simp only [smul_eq_mul,RingHom.id_apply,←tsum_mul_left]
    exact tsum_congr fun _=>by simp [term,mul_left_comm _ c]
def read:Seq→L[ℝ] ℝ:=readLin.mkContinuous (∑' n, weight n) (by
  intro f
  rw [←tsum_mul_right]
  exact (norm_tsum_le_tsum_norm (norm_sum f)).trans ((norm_sum f).tsum_le_tsum (low f) (weight_sum.mul_right _)))
theorem product (f g:Seq): HasSum (fun n=>weight (n+1)*raw f g n) (read f*read g):=by
  have hh:= (summable_norm_sum_mul_antidiagonal_of_summable_norm (norm_sum f) (norm_sum g)).of_norm.hasSum
  rw [←tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (norm_sum f) (norm_sum g)] at hh
  have he : (fun n=>weight (n+1)*raw f g n)=(fun n=>∑ j∈Finset.antidiagonal n, term f j.1*term g j.2):=by
    ext n
    rw [raw,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj=>?_ 
    have hs:=Finset.mem_antidiagonal.mp hj
    have ha : weight (n+1)=weight j.1*weight j.2:=by unfold weight;rw [←pow_add];congr 1;omega
    rw [ha];unfold term;ring
  rw [he];exact hh

abbrev Bi:=Seq×Seq
abbrev Quad := ℝ×ℝ×ℝ
def poly (b:Quad) (x y:ℝ):=b.1*x^2+b.2.1*x*y+b.2.2*y^2
def multi (b:Quad) (p:Bi) (n:ℕ):=b.1*raw p.1 p.1 n+b.2.1*raw p.1 p.2 n+b.2.2*raw p.2 p.2 n
theorem poly_sum (b:Quad) (p:Bi) :
    HasSum (fun n=>weight (n+1)*multi b p n) (poly b (read p.1) (read p.2)):=by
  have h:=(((product p.1 p.1).mul_left b.1).add ((product p.1 p.2).mul_left b.2.1)).add
    ((product p.2 p.2).mul_left b.2.2)
  simpa only [poly,multi,mul_add,pow_two,mul_assoc,mul_left_comm (weight _)] using h
theorem evaluate (p:Bi) (b:Quad) (f:Seq) (s:ℝ) (hz:f 0=0)
    (hk:∀ n, f (n+1)=s*multi b p n):read f=s*poly b (read p.1) (read p.2):=by
  change (∑' n,term f n)=_
  rw [(term_sum f).tsum_eq_zero_add,term,hz,mul_zero,zero_add]
  have hh:=((poly_sum b p).mul_left s).tsum_eq
  simpa only [term,hk,mul_left_comm _ s] using hh
end Chambers.Strand
