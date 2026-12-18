import StrandImplicit261

/-! Degree-wise homogeneity of the branch
    coefficients in their amplitude. -/
open Filter Set Function BoundedContinuousFunction
open scoped Topology ContDiff BoundedContinuousFunction
noncomputable section
namespace Chambers.Strand

structure Row (p : Normal) (s : ℝ) (w : Bi) : Prop where
  rate : 0<p.1
  first : w.1 0=2
  second : w.2 0=0
  one : ∀ n:ℕ, (n+1)*w.1 (n+1)=s*multi p.2.1 w n
  two : ∀ n:ℕ, (n+2+p.1)*w.2 (n+1)=s*multi p.2.2 w n

theorem extract {p q:Normal} {t:ℝ} {w:Bi} (hp:0<p.1) (hq:0<q.1) (he:solve p ((q,t),w)=(star,0)) :
    Row q t w:=by
  have hb : w=(star,0)+response p.1 (q,t) w:=sub_eq_iff_eq_add.mp he
  have hu (n:ℕ):w.1 n=star n+t*duo q.2.1 w n:=congrArg (fun x:Bi=>x.1 n) hb
  have hv (n:ℕ):w.2 n=divisor p.1 true n*(t*duo q.2.2 w n)+(p.1-q.1)*(divisor p.1 false n*w.2 n):=by
    simpa [response] using congrArg (fun x:Bi=>x.2 n) hb
  refine ⟨hq,by simpa using hu 0,by simpa using hv 0,?_,?_⟩
  · intro n
    have hn: (n:ℝ)+1≠0:=by positivity
    rw [hu,star_succ,zero_add,duo_succ]
    field_simp
  intro n
  have hn:(n:ℝ)+1≠0:=by positivity
  have ht:=hv (n+1)
  simp only [divisor_succ,abs_of_pos hp,ite_true,Bool.false_eq_true,ite_false,duo_succ] at ht
  field_simp at ht
  linarith only [ht]

theorem rows {p:Normal} (hp:0<p.1):∃ h:Mark→Bi,AnalyticAt ℝ h (p,0) ∧
    ∀ᶠ v in 𝓝 (p,0),Row v.1 v.2 (h v):=by
  obtain ⟨h,ha,he⟩:=implicit_coeff p
  refine ⟨h,ha,?_⟩
  filter_upwards [he,continuousAt_fst.fst.eventually_const_lt hp] with v he hv
  exact extract hp hv he
variable {p:Normal} {w z:Bi} {s t:ℝ}
theorem Row.zero (h:Row p 0 w):w=(star,0):=by
  apply Prod.ext
  · ext n
    cases n with
    | zero=>exact h.first
    | succ n=>exact (mul_eq_zero.mp ((h.one n).trans (zero_mul _))).resolve_left (by positivity)
  ext n
  cases n with
  | zero=>exact h.second
  | succ n=>
    have hp:=h.rate
    exact (mul_eq_zero.mp ((h.two n).trans (zero_mul _))).resolve_left (by positivity)

theorem Row.scale (h:Row p s w) (k:Row p t z) (n:ℕ) :
    t^n*w.1 n=s^n*z.1 n ∧ t^n*w.2 n=s^n*z.2 n:=by
  induction n using Nat.strong_induction_on with
  | h n ih=>
    cases n with
    | zero=>simp [h.first,k.first,h.second,k.second]
    | succ n=>
      have hh (f g:Bi→Seq)
          (hf:∀ m<n+1,t^m*f w m=s^m*f z m) (hg:∀ m<n+1,t^m*g w m=s^m*g z m):
          t^n*raw (f w) (g w) n=s^n*raw (f z) (g z) n:=by
        simp only [raw,Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj=>?_
        have he:=Finset.mem_antidiagonal.mp hj
        have hz:=hf j.1 (by omega)
        have hy:=hg j.2 (by omega)
        rw [←he,pow_add,pow_add,mul_mul_mul_comm,hz,hy,mul_mul_mul_comm]
      have he (b:Quad):t^n*multi b w n=s^n*multi b z n:=by
        have hu (m) (hm:m<n+1):t^m*w.1 m=s^m*z.1 m:=(ih m hm).1
        have hv (m) (hm:m<n+1):t^m*w.2 m=s^m*z.2 m:=(ih m hm).2
        have h₁:=hh Prod.fst Prod.fst hu hu
        have h₂:=hh Prod.fst Prod.snd hu hv
        have h₃:=hh Prod.snd Prod.snd hv hv
        unfold multi
        linear_combination b.1*h₁+b.2.1*h₂+b.2.2*h₃
      have hp:=h.rate
      constructor
      · apply mul_left_cancel₀ (by positivity:(n:ℝ)+1≠0)
        rw [pow_succ,pow_succ]
        linear_combination t^n*t*(h.one n) - s^n*s*(k.one n) +s*t*(he p.2.1)
      · apply mul_left_cancel₀ (by positivity:(n:ℝ)+2+p.1≠0)
        rw [pow_succ,pow_succ]
        linear_combination t^n*t*(h.two n) - s^n*s*(k.two n) +s*t*(he p.2.2)
end Chambers.Strand
