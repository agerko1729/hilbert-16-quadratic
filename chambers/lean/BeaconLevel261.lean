import BeaconLadder261
open Set Filter Function MeasureTheory FourCycles
open ChamberPressure ChamberLoopBarrier ChamberNegativeRank
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Beacon
open ChamberNegativeAction (Range)
variable {f g:Branch} {p:Params} {q y x l u A h e s t:ℝ} {w:ℝ→ℝ}
def factor (q:ℝ):ℕ→ℝ
  | 0=>1
  | n+1=>factor q n*(q-n)
theorem step_ray (q:ℝ) (n:ℕ) (hy:0<y):step (ray q) n y=factor q n*ray (q-n) y:=by
  induction n generalizing y with
  | zero=>simp [step,factor]
  | succ n hn=>
    have he:step (ray q) n=ᶠ[𝓝 y] fun z=>factor q n*ray (q-n) z:=(eventually_gt_nhds hy).mono fun _ hz=>hn hz
    rw [step,he.deriv_eq,((rate_ray hy).const_mul _).deriv,factor,Nat.cast_add,Nat.cast_one,←sub_sub]
    ring
def Shape (s:ℝ) (w:ℝ→ℝ):Prop:=Form w ∧ ∀ n:ℕ,∀ y>0,0<(s*(-1)^n)*step w (n+1) y
theorem ray_shape (hq:q<1) (hs:0<s*q):Shape s (ray q):=by
  have ha:∀ n:ℕ,0<(s*(-1)^n)*factor q (n+1):=by
    intro n;induction n with
    | zero=>simpa [factor] using hs
    | succ n hn=>
      have hb:q<(n+1:ℕ):=hq.trans_le (by exact_mod_cast Nat.succ_le_succ n.zero_le)
      rw [pow_succ,factor]
      nlinarith only [mul_pos hn (sub_pos.mpr hb)]
  refine ⟨fun _ hy=>ray_reg hy,fun n y hy=>?_⟩
  rw [step_ray _ _ hy,←mul_assoc]
  exact mul_pos (ha n) (Real.rpow_pos_of_pos hy _)
theorem Shape.next (hh:Shape s w) (hx:0<x):Shape (-s) (dd w x):=by
  refine ⟨hh.1.dd x,fun n y hy=>?_⟩
  apply inherit_sign hh.1 (n+1) hx hy
  intro z hz
  convert hh.2 (n+1) z hz using 1
  rw [pow_succ];ring
variable {F:ℝ→ℝ}
theorem step_pair (hF:Form F) (hw:Form w) (n:ℕ) (hy:0<y):
    step (fun z=>s*F z+t*w z) n y=s*step F n y+t*step w n y:=by
  induction n generalizing y with
  | zero=>rfl
  | succ n hn=>
    have he:step (fun z=>s*F z+t*w z) n=ᶠ[𝓝 y] fun z=>s*step F n z+t*step w n z:=
      (eventually_gt_nhds hy).mono fun _ hz=>hn hz
    rw [step,he.deriv_eq,(((hF.der n hy).const_mul s).fun_add ((hw.der n hy).const_mul t)).deriv]
theorem Shape.pair (ha:Shape s F) (hb:Shape t w):Shape 1 (fun z=>s*F z+t*w z):=by
  refine ⟨fun y hy=>(analyticAt_const.mul (ha.1 y hy)).add (analyticAt_const.mul (hb.1 y hy)),fun n y hy=>?_⟩
  rw [step_pair ha.1 hb.1 _ hy]
  linarith only [ha.2 n y hy,hb.2 n y hy]
theorem active_shape (hA:0<A) (hq:q<0) (hh:0<1+q):Shape 1 (active q A):=by
  have ht:1+q<1:=by linarith
  have hr:=((ray_shape ht (mul_pos hA hh)).next hA).next hA
  have hu:Shape q (dd (ray (1+q)) A):=by simpa using ((ray_shape ht (mul_pos (neg_pos.mpr hq) hh)).next hA)
  rw [neg_neg] at hr
  exact hr.pair hu

end Chambers.Rock.Beacon
