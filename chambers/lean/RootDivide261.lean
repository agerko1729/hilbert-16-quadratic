import RootIntegral261
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FieldSimp

/-! Division by a moving node preserves smoothness of a real
germ. This includes the diagonal where the two nodes coincide. -/
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace Chambers.RootsChart
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "J" => Icc (0:ℝ) 1

def Smooth (f : X → Y) (x : X) := ∀ n : ℕ, ContDiffAt ℝ n f x
variable {f : X × ℝ → ℝ} {c : X → ℝ} {x : X} {z : X × ℝ}

def cut (f : X × ℝ → ℝ) (c : X → ℝ) (z : X × ℝ) :=
  dslope (fun t => f (z.1,t)) (c z.1) z.2
def segment (c : X → ℝ) (p : (X × ℝ) × ℝ) :=
  (p.1.1,c p.1.1+p.2*(p.1.2-c p.1.1))
def slopeOf (f : X × ℝ → ℝ) (z : X × ℝ) := fderiv ℝ f z (0,1)

theorem along {r : ℝ} (h : DifferentiableAt ℝ f (x,r)) :
    HasDerivAt (fun t => f (x,t)) (slopeOf f (x,r)) r :=
  h.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const r x).prodMk (hasDerivAt_id' r))

theorem slope_smooth {n : ℕ} (h : ContDiffAt ℝ (n+1) f z) : ContDiffAt ℝ n (slopeOf f) z :=
  h.fderiv_right_succ.clm_apply contDiffAt_const

theorem cut_int (h : ∀ t ∈ J, ContDiffAt ℝ 1 f (segment c (z,t))) :
    cut f c z = integral (slopeOf f ∘ segment c) z := by
  let a := c z.1
  let b := z.2-a
  have hcont : Continuous (fun t : ℝ => segment c (z,t)) := by unfold segment; dsimp only; fun_prop
  have hi : IntervalIntegrable (fun t => slopeOf f (segment c (z,t))) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    intro t ht
    have hh := slope_smooth (n:=0) (by simpa using h t ht)
    exact (hh.continuousAt.comp (f:=fun t => segment c (z,t)) hcont.continuousAt).continuousWithinAt
  by_cases he : z.2 = a
  · have hd := (h 0 (by simp)).differentiableAt one_ne_zero
    have ht : DifferentiableAt ℝ f (z.1,a) := by simpa [segment] using hd
    simp [cut,integral,segment,he,a,(along ht).deriv]
  have hd (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun t => f (z.1,a+t*b)) (slopeOf f (segment c (z,t))*b) t := by
    have hh := (h t (by simpa using ht)).differentiableAt one_ne_zero
    have harg : HasDerivAt (fun t => a+t*b) b t := by
      simpa using ((hasDerivAt_id' t).mul_const b).const_add a
    exact (along hh).comp t harg
  have hv := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi.mul_const b)
  rw [intervalIntegral.integral_mul_const,one_mul,zero_mul,add_zero,
    show a+b = z.2 by unfold b; ring] at hv
  change dslope (fun t => f (z.1,t)) a z.2 = _
  rw [dslope_of_ne _ he,slope_def_field]
  exact (div_eq_iff (sub_ne_zero.mpr he)).mpr hv.symm

theorem cut_smooth (hf : Smooth f (x,0)) (hc : Smooth c x) (he : c x=0) :
    Smooth (cut f c) (x,0) := by
  have hz (t : ℝ) : segment c ((x,0),t) = (x,0) := by simp [segment,he]
  have hs (t : ℝ) (k : ℕ) : ContDiffAt ℝ k (segment c) ((x,0),t) := by
    have ha : ContDiffAt ℝ k (fun z : (X × ℝ) × ℝ => c z.1.1) ((x,0),t) :=
      (hc k).comp _ (contDiffAt_fst.fst)
    exact contDiffAt_fst.fst.prodMk (ha.add (contDiffAt_snd.mul (contDiffAt_fst.snd.sub ha)))
  have hm : ∀ᶠ z in 𝓝 (x,(0:ℝ)), ∀ t ∈ J, ContDiffAt ℝ 1 f (segment c (z,t)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    exact (hs t 1).continuousAt.eventually (by rw [hz]; exact (hf 1).eventually (by simp))
  have heq : cut f c =ᶠ[𝓝 (x,0)] integral (slopeOf f ∘ segment c) := hm.mono fun _ h => cut_int h
  intro k
  apply ContDiffAt.congr_of_eventuallyEq _ heq
  apply smooth_int
  intro t _
  have h₀ : ContDiffAt ℝ (k+1) f (segment c ((x,0),t)) := by rw [hz]; simpa using hf (k+1)
  exact (slope_smooth h₀).comp _ (hs t k)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem cut_zero (hz : f (z.1,c z.1)=0) (hn : z.2 ≠ c z.1) :
    cut f c z=0 ↔ f z=0 := by
  rw [cut,dslope_of_ne _ hn,slope_def_field,hz,sub_zero,div_eq_zero_iff]
  simp [sub_ne_zero.mpr hn]

end Chambers.RootsChart
