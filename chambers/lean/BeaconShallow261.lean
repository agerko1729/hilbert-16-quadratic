import BeaconSoft261
open Set Filter Function MeasureTheory FourCycles
open ChamberPressure ChamberLoopBarrier ChamberNegativeRank
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Beacon
open ChamberNegativeAction (Range)
variable {f g:Branch} {p:Params} {q y x l u A h e s t:ℝ} {w:ℝ→ℝ}
def hull (q:ℝ):ℕ→ℝ→ℝ
  | 0,u=>q-(1+q)*u+u^2
  | n+1,u=>(q-n)*hull q n u-u*(1-u)*deriv (hull q n) u
theorem hull_reg (q:ℝ) (n:ℕ) (u:ℝ):AnalyticAt ℝ (hull q n) u:=by
  induction n with
  | zero=>apply ContDiffAt.analyticAt;change ContDiffAt ℝ ω (fun u:ℝ=>q-(1+q)*u+u^2) u;fun_prop
  | succ n h=>exact (analyticAt_const.mul h).sub ((analyticAt_id.mul (analyticAt_const.sub analyticAt_id)).mul h.deriv)
theorem shade_form:Form (shade q):=by
  intro y hy
  apply (ray_reg hy).neg.mul
  apply ContDiffAt.analyticAt;unfold hill;fun_prop (disch:=positivity)
theorem hull_step (q:ℝ) (n:ℕ) (hy:0<y):step (shade q) n y=ray (q-n) y*hull q n (bank y):=by
  induction n generalizing y with
  | zero=>simp only [Nat.cast_zero,sub_zero,step,hull,bank,shade,hill];field_simp;ring
  | succ n hn=>
    have hs:step (shade q) n=ᶠ[𝓝 y] fun x=>ray (q-n) x*hull q n (bank x):=(eventually_gt_nhds hy).mono fun _ h=>hn h
    have hd:HasDerivAt (fun x=>hull q n (bank x)) (deriv (hull q n) (bank y)*(-bank y^2)) y:=
      (hull_reg q n (bank y)).differentiableAt.hasDerivAt.comp _ (rate_bank hy)
    rw [step,hs.deriv_eq,((rate_ray hy).fun_mul hd).deriv,Nat.cast_add,Nat.cast_one,←sub_sub,cut_ray hy]
    simp only [hull]
    have he:y*bank y=1-bank y:=by unfold bank;field_simp;ring
    field_simp
    linear_combination -bank y*ray (q-↑n) y*deriv (hull q n) (bank y)*he
def weakShade (q s y:ℝ):=shade q y-s*ray q y
theorem shade_rise (hq:q<0):∃ s> (0:ℝ),Rise (weakShade q s):=by
  have h (n:ℕ):∃ t:ℝ,∀y>0,|hull q n (bank y)|≤t:=by
    have ht:Continuous (hull q n):=continuous_iff_continuousAt.mpr (fun x=>(hull_reg q n x).continuousAt)
    obtain ⟨t,h⟩:=isCompact_Icc.bddAbove_image (K:=Icc (0:ℝ) 1) ht.abs.continuousOn
    exact ⟨t,fun y hy=>h (mem_image_of_mem _ ⟨(bank_pos hy).le,(bank_lt hy).le⟩)⟩
  obtain ⟨a,ha⟩:=h 2
  obtain ⟨b,hb⟩:=h 3
  have h₂:0<factor q 2:=by simpa [factor] using mul_pos_of_neg_of_neg hq (show q-1<0 by linarith)
  have h₃:factor q 3<0:=mul_neg_of_pos_of_neg h₂ (by linarith)
  obtain ⟨s,hs⟩:=exists_gt (max 0 (max (a/factor q 2) (b/(-factor q 3))))
  rw [max_lt_iff,max_lt_iff,div_lt_iff₀ h₂,div_lt_iff₀ (neg_pos.mpr h₃)] at hs
  have hr:Form (ray q):=fun _ hy=>ray_reg hy
  refine ⟨s,hs.1,fun _ hy=>(shade_form _ hy).sub (analyticAt_const.mul (hr _ hy)),fun y hy=>?_⟩
  have he (n:ℕ):step (weakShade q s) n y=ray (q-n) y*(hull q n (bank y)-s*factor q n):=by
    rw [show weakShade q s=fun z=>1*shade q z+(-s)*ray q z by unfold weakShade;funext x;ring,
      step_pair shade_form hr _ hy,hull_step _ _ hy,step_ray _ _ hy]
    ring
  rw [he,he]
  exact ⟨mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hy _) (sub_neg.mpr ((abs_le.mp (ha y hy)).2.trans_lt hs.2.1)),
    mul_pos (Real.rpow_pos_of_pos hy _) (by linarith only [(abs_le.mp (hb y hy)).1,hs.2.2])⟩

end Chambers.Rock.Beacon
