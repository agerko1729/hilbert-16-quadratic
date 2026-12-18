import SitesTrace261
import SitesJet261

/-! Triangular surjectivity for paired launch equations. The first
pivot is the scalar detuning of the linearization. -/
open Function Filter Set
open scoped Topology
noncomputable section
namespace Chambers.RootsChart
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ}

def Pivot (T : X →L[ℝ] Sites m) (i : Fin m) : Prop :=
  ∃ v, T v i ≠ 0 ∧ ∀ j, j < i → T v j = 0

theorem triangular {T : X →L[ℝ] Sites m} (h : ∀ i, Pivot T i) : Surjective T := by
  intro w
  have solve : ∀ k ≤ m, ∃ x, ∀ i : Fin m, i.val < k → T x i = w i := by
    intro k hk
    induction k with
    | zero => exact ⟨0,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ k ih =>
      obtain ⟨x,hx⟩ := ih (by omega)
      let t : Fin m := ⟨k,hk⟩
      obtain ⟨v,hn,hv⟩ := h t
      refine ⟨x+((w t-T x t)/T v t) • v,fun i hi => ?_⟩
      rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      by_cases hlt : i.val < k
      · rw [hx i hlt,hv i hlt,mul_zero,add_zero]
      have heq : i = t := Fin.ext (by change i.val=k; omega)
      rw [heq,div_mul_cancel₀ _ hn]
      ring
  obtain ⟨x,hx⟩ := solve m le_rfl
  exact ⟨x,funext fun i => hx i i.isLt⟩

theorem pivot_of_curve {e : X → Sites m} {x : X} (hd : DifferentiableAt ℝ e x) {i : Fin m}
    {q : ℝ → X} (hq : DifferentiableAt ℝ q 0) (hx : q 0=x)
    {k : ℝ} (hk : k≠0) (he : HasDerivAt (fun t => e (q t) i) k 0)
    (hi : ∀ j < i, ∀ᶠ t in 𝓝 (0:ℝ), e (q t) j=0) : Pivot (fderiv ℝ e x) i := by
  have hd' := hd.hasFDerivAt
  rw [←hx] at hd'
  have h := hd'.comp_hasDerivAt 0 hq.hasDerivAt
  rw [hx] at h
  have hm (j : Fin m) : HasDerivAt (fun t => e (q t) j) (fderiv ℝ e x (deriv q 0) j) 0 :=
    (hasDerivAt_pi.mp h) j
  refine ⟨deriv q 0,((hm i).unique he).symm ▸ hk,fun j hj => ?_⟩
  exact (hm j).unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq (hi j hj))

end Chambers.RootsChart
namespace Chambers.Hopf
open FourCycles.Confinement (Signed ZeroTrace LyapOrder origin turnTime)
open FourCycles.Confinement.Hopf (Half)
open RootsChart
variable {f : Coeff} {p : Plane} {m : ℕ} {H : Signed (field f) p}

def diag (B : Half H) (m : ℕ) (w : Mark) := chart B m (w,0)

theorem diag_deriv (B : Half H) (h : ZeroTrace (field f) p) (he : vel f p=0) (m : ℕ) :
    DifferentiableAt ℝ (diag B m) (f,p) := by
  have hc : ContDiffAt ℝ 1 (chart B m) ((f,p),0) := (chain B h he m).smooth 1
  exact (hc.comp (f:=fun z => (z,(0:Sites m))) (f,p)
    (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero

theorem trace_pivot (B : Half H) (h : ZeroTrace (field f) p) (he : vel f p=0)
    (i : Fin m) (hi : i.val=0) : Pivot (fderiv ℝ (diag B m) (f,p)) i := by
  let q := fun t => (drift f p t,p)
  have hq : DifferentiableAt ℝ q 0 := (drift_smooth f p).contDiffAt.analyticAt.differentiableAt.prodMk
    (differentiableAt_const _)
  have hx : q 0=(f,p) := by simp [q,drift_start]
  have ht : Tendsto q (𝓝 0) (𝓝 (f,p)) := hx ▸ hq.continuousAt.tendsto
  let T := fun t => Signed.timeOf H (rad (q t))
  have hT : T 0=turnTime (field f) p := by rw [show T 0=Signed.timeOf H (rad (q 0)) from rfl,hx];exact Signed.time_base _
  have hd : DifferentiableAt ℝ T 0 := by
    have hb : DifferentiableAt ℝ (fun w => rad (q w)) 0 :=
      ((data_smooth.contDiffAt.analyticAt.differentiableAt.comp _ hq).prodMk (differentiableAt_const 0))
    have hp := (Signed.time_analytic H).differentiableAt
    rw [show origin (field f) p=rad (q 0) by rw [hx];rfl] at hp
    exact hp.comp (f:=fun w => rad (q w)) 0 hb
  have hv : (fun t => diag B m (q t) i) =ᶠ[𝓝 0] (fun t => Real.exp (t*T t)-1) := by
    filter_upwards [ht.eventually (gap_zero H h)] with t hv
    have hz : vel (q t).1 (q t).2=0 := (drift_zero _ _ _).trans he
    rw [diag,chart_coeff,guide_self hz,hi,mul_zero]
    change Signed.gap H (rad (q t)) = _
    rw [(hv hz).2,show tr (q t).1 (q t).2/2=t by
      dsimp [q]; rw [drift_tr,←field_trace,h.trace];ring]
  have hD : HasDerivAt (fun t => Real.exp (t*T t)-1) (turnTime (field f) p) 0 := by
    simpa [hT] using (((hasDerivAt_id' (0:ℝ)).fun_mul hd.hasDerivAt).exp.sub_const 1)
  apply pivot_of_curve (diag_deriv B h he m) hq hx h.Tpos.ne' (hD.congr_of_eventuallyEq hv)
  intro j hj; omega

end Chambers.Hopf
