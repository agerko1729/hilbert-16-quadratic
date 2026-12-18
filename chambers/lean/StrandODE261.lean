import StrandRows261
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! A saddle branch solves the invariance
    equation s B'(s) = F(B(s)) and has unit
    initial tangent in the expanding direction. -/
open Filter Set Function BoundedContinuousFunction
open scoped Topology ContDiff BoundedContinuousFunction
noncomputable section
namespace Chambers.Strand

variable {p:Normal} {s:ℝ} {h:ℝ→Bi}
theorem homogeneous {f:ℝ→ℝ} {n:ℕ} {d:ℝ} (hs:s≠0)
    (hh:∀ᶠ t in 𝓝 s,t^n*f s=s^n*f t) (hd:HasDerivAt f d s):s*d=n*f s:=by
  have hc : HasDerivAt (fun t:ℝ=>s*t) s 1:=by simpa using (hasDerivAt_id' 1).const_mul s
  have he : (fun t=>t^n*f s) =ᶠ[𝓝 1] (fun t=>f (s*t)):=by
    filter_upwards [(show Tendsto (fun t:ℝ=>s*t) (𝓝 1) (𝓝 s) by simpa using hc.continuousAt.tendsto).eventually hh]
      with t ht
    apply mul_left_cancel₀ (pow_ne_zero n hs)
    simpa only [mul_pow,mul_assoc] using ht
  have hm:=((hd.comp_of_eq 1 hc (mul_one s).symm).congr_of_eventuallyEq he).unique
    (((hasDerivAt_id' (1:ℝ)).pow n).mul_const (f s))
  simpa [mul_comm] using hm

theorem euler {q:Bi} (hr:∀ᶠ t in 𝓝 s,Row p t (h t)) (hd:HasDerivAt h q s) (n:ℕ) :
    s*q.1 n=n*(h s).1 n ∧ s*q.2 n=n*(h s).2 n:=by
  have hw:=hr.self_of_nhds
  by_cases hz:s=0
  · subst s
    rw [hw.zero]
    cases n <;>simp
  have hs:=hr.mono fun _ hu=>hw.scale hu n
  let L:Seq→L[ℝ] ℝ:=evalCLM ℝ n
  have h₁:HasDerivAt (fun t=>(h t).1 n) (q.1 n) s:=L.hasFDerivAt.comp_hasDerivAt _ hd.fst
  have h₂:HasDerivAt (fun t=>(h t).2 n) (q.2 n) s:=L.hasFDerivAt.comp_hasDerivAt _ hd.snd
  exact ⟨homogeneous hz (hs.mono fun _ e=>e.1) h₁,homogeneous hz (hs.mono fun _ e=>e.2) h₂⟩

abbrev Pt := ℝ×ℝ
def flow (p:Normal) (z:Pt):Pt:=(z.1+poly p.2.1 z.1 z.2,-p.1*z.2+poly p.2.2 z.1 z.2)
def castB (z:Bi):Pt:=(read z.1,read z.2)
theorem differential {q:Bi} (hr:∀ᶠ t in 𝓝 s,Row p t (h t)) (hd:HasDerivAt h q s) :
    ∃ d:Pt,HasDerivAt (fun t=>t • castB (h t)) d s ∧ (s=0 → d=(1,0)) ∧
      s • d=flow p (s • castB (h s)):=by
  have hc:HasDerivAt (fun t=>castB (h t)) (castB q) s:=
    (read.hasFDerivAt.comp_hasDerivAt _ hd.fst).prodMk (read.hasFDerivAt.comp_hasDerivAt _ hd.snd)
  refine ⟨_,(hasDerivAt_id' s).smul hc,?_,?_⟩
  · intro he
    subst s
    rw [hr.self_of_nhds.zero]
    simp [castB]
  have hj (n):=euler hr hd n
  have hw:=hr.self_of_nhds
  have h₁: read (s • q.1)=s*poly p.2.1 (read (h s).1) (read (h s).2):=by
    apply evaluate
    · simpa using (hj 0).1
    intro n
    change s*q.1 (n+1)=_
    rw [(hj _).1,Nat.cast_add,Nat.cast_one,hw.one]
  have h₂: read (s • q.2+(1+p.1) • (h s).2)=s*poly p.2.2 (read (h s).1) (read (h s).2):=by
    apply evaluate
    · simpa [hw.second] using (hj 0).2
    intro n
    change s*q.2 (n+1)+(1+p.1)*(h s).2 (n+1)=_
    rw [(hj _).2,Nat.cast_add,Nat.cast_one,←hw.two]
    ring
  simp only [map_add,map_smul,smul_eq_mul,poly] at h₁ h₂
  ext <;>simp [flow,castB,poly]
  · linear_combination s*h₁
  · linear_combination s*h₂

theorem branch (hp:0<p.1):∃ g:Mark→Pt,AnalyticAt ℝ g (p,0) ∧
    (∀ q,g (q,0)=0) ∧ ∀ᶠ z in 𝓝 (p,0),∃ d:Pt,HasDerivAt (fun t=>g (z.1,t)) d z.2 ∧
      (z.2=0 → d=(1,0)) ∧ z.2 • d=flow z.1 (g z):=by
  obtain ⟨h,ha,hr⟩:=rows hp
  let g (z:Mark):=z.2 • castB (h z)
  refine ⟨g,?_,by simp [g],?_⟩
  · have hd:ContDiffAt ℝ ω h (p,0):=ha.contDiffAt
    apply ContDiffAt.analyticAt
    unfold g castB
    fun_prop
  filter_upwards [ha.eventually_analyticAt,eventually_eventually_nhds.mpr hr] with z ha hr
  have he:HasDerivAt (fun t:ℝ=>(z.1,t)) (0,1) z.2:=(hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)
  exact differential (he.continuousAt.eventually hr) (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt _ he)
end Chambers.Strand
