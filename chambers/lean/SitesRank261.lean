import SitesPivot261
import Unfold261

/-! Nonzero pivots by explicit oscillator deformations through
the cubic and quintic strata. -/
open Function Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Hopf
open FourCycles.Confinement (Signed ZeroTrace LyapOrder origin turnTime freq)
open FourCycles.Confinement.Hopf (Half)
open FourCycles.Focus.General (mode Quad Form D4 D6 F4 F6 pull shape wave frame back)
open RootsChart
variable {f : Coeff} {p : Plane} {m : ℕ} {H : Signed (field f) p}

theorem deform_diff (f : Coeff) (p : Plane) (U : ℝ → Quad)
    (ha : DifferentiableAt ℝ (fun t => (U t).p) 0) (hb : DifferentiableAt ℝ (fun t => (U t).q) 0)
    (hc : DifferentiableAt ℝ (fun t => (U t).r) 0) (hd : DifferentiableAt ℝ (fun t => (U t).u) 0)
    (he : DifferentiableAt ℝ (fun t => (U t).v) 0) (hk : DifferentiableAt ℝ (fun t => (U t).w) 0) :
    DifferentiableAt ℝ (fun t => (deform f p (U t),p)) 0 := by
  refine DifferentiableAt.prodMk ?_ (differentiableAt_const _)
  apply differentiableAt_pi.mpr
  intro i
  fin_cases i <;> simp [deform,replace,pull,shape,wave,frame,back] <;> fun_prop

theorem deform_pref (f : Coeff) (p : Plane) (V : Quad) (n : ℕ) :
    pref (deform f p V,p) n = pref (f,p) n := by
  simp only [pref,deform,turnTime,freq,field_det,replace_det]

theorem mode_pivot (B : Half H) (h : ZeroTrace (field f) p) (he : vel f p=0)
    (P : LyapOrder (field f) p (2*m)) (i : Fin m) {n : ℕ} (hn : n-2=2*i.val)
    {Q : ℝ → Quad} (hQ : Q 0=mode (field f) p)
    (hq : DifferentiableAt ℝ (fun t => (deform f p (Q t),p)) 0)
    {v : ℝ → ℝ} {k : ℝ} (hv : HasDerivAt v k 0) (hz : v 0=0) (hk : k≠0)
    (hv' : ∀ᶠ t in 𝓝 (0:ℝ), t≠0 → v t≠0 ∧ ∃ c, Nonempty (Form (Q t) n c (v t))) :
    Pivot (fderiv ℝ (diag B m) (f,p)) i := by
  let q := fun t => (deform f p (Q t),p)
  have hx : q 0=(f,p) := by simp [q,hQ,deform_start f p h]
  change DifferentiableAt ℝ q 0 at hq
  have ht : Tendsto q (𝓝 0) (𝓝 (f,p)) := hx ▸ hq.continuousAt.tendsto
  have hj : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j : Fin m, j ≤ i → diag B m (q t) j =
      (0:ℝ)^(2*i.val-2*j.val) * (pref (f,p) (n-2) * v t) := by
    filter_upwards [ht.eventually (jet_form H),hv'] with t hh hf j hj
    by_cases ht : t=0
    · rw [ht,hx,hz,diag,chart_base B h he P];simp
    obtain ⟨hvn,c,⟨J⟩⟩ := hf ht
    have heq : vel (q t).1 (q t).2=0 := (replace_zero _ _ _).trans he
    have hw : ZeroTrace (field (q t).1) (q t).2 := by
      apply zeroTrace
      · rw [show tr (q t).1 (q t).2=tr f p from replace_tr _ _ _,←field_trace,h.trace]
      rw [show det (q t).1 (q t).2=det f p from replace_det _ _ _,←field_det];exact h.det
    have hm : mode (field (q t).1) (q t).2=Q t := deform_spec f p _ h
    have ha := hh n c _ (hm.symm ▸ J) hvn heq hw (2*j.val) (by omega)
    rw [diag,chart_coeff,guide_self heq]
    change jet H (q t) (2*j.val) = _
    rw [ha,show pref (q t) (n-2)=pref (f,p) (n-2) from deform_pref _ _ _ _,hn]
  have hi : (fun t => diag B m (q t) i) =ᶠ[𝓝 0] (fun t => pref (f,p) (n-2)*v t) := by
    filter_upwards [hj] with t h
    simpa using h i le_rfl
  apply pivot_of_curve (diag_deriv B h he m) hq hx (mul_ne_zero (pref_pos _ _ h).ne' hk)
    ((hv.const_mul (pref (f,p) (n-2))).congr_of_eventuallyEq hi)
  intro j hlt
  filter_upwards [hj] with t h
  rw [h j hlt.le,zero_pow (by omega),zero_mul]

theorem tilt_pivot (B : Half H) (h : ZeroTrace (field f) p) (he : vel f p=0)
    (P : LyapOrder (field f) p (2*m)) (i : Fin m) (hi : i.val=1)
    (hf : first f p=0) (hr : second f p≠0 ∨ third f p≠0) :
    Pivot (fderiv ℝ (diag B m) (f,p)) i := by
  let C := mode (field f) p
  let Q := tilt C
  have hQ : Q 0=mode (field f) p := by simp [Q,tilt,C]
  have hq : DifferentiableAt ℝ (fun t => (deform f p (Q t),p)) 0 := by
    apply deform_diff <;> dsimp [Q,tilt] <;> fun_prop
  let k := -((C.p+C.r)^2 + (C.u+C.w)^2)/8
  have hk : k≠0 := by
    have hn : C.p+C.r≠0 ∨ C.u+C.w≠0 := FourCycles.Focus.General.nonharmonic hr
    have hp : 0 < (C.p+C.r)^2 + (C.u+C.w)^2 := by rcases hn with h|h <;> positivity
    dsimp [k]; linarith
  have hv : HasDerivAt (fun t => t*k) k 0 := by simpa using (hasDerivAt_id' (0:ℝ)).mul_const k
  apply mode_pivot B h he P i (n:=4) (by omega) hQ hq hv (zero_mul _) hk
  apply Eventually.of_forall
  intro t ht
  have hh : 8*D4 C = 0 := hf
  have hD : D4 (Q t)=t*k := by
    have hp := tilt_first C t
    rw [hh] at hp
    unfold Q k; linear_combination hp/8
  exact ⟨mul_ne_zero ht hk,_,⟨hD ▸ F4 (Q t)⟩⟩

theorem slice_pivot (B : Half H) (h : ZeroTrace (field f) p) (he : vel f p=0)
    (P : LyapOrder (field f) p (2*m)) (i : Fin m) (hi : i.val=2)
    (hf : first f p=0) (hq : second f p=0) (hr : third f p≠0) :
    Pivot (fderiv ℝ (diag B m) (f,p)) i := by
  let C := mode (field f) p
  let k := FourCycles.Focus.General.twist C / 192
  let Q := fun t => FourCycles.Focus.General.project C (5-t)
  have h₁ : D4 C=0 := by simpa [first,C] using hf
  obtain ⟨hC,hk⟩ := FourCycles.Focus.General.septic_location h₁ hq hr
  have hQ : Q 0=mode (field f) p := by simp only [Q,sub_zero,←hC];rfl
  have hdiff : DifferentiableAt ℝ (fun t => (deform f p (Q t),p)) 0 := by
    apply deform_diff <;> dsimp [Q,FourCycles.Focus.General.project,FourCycles.Focus.General.slice] <;> fun_prop
  have hk' : k≠0 := div_ne_zero hk (by norm_num)
  let v := fun t => (5-t)*t*k
  have hv : HasDerivAt v (5*k) 0 := by
    simpa [v] using (((hasDerivAt_id' (0:ℝ)).const_sub 5).fun_mul (hasDerivAt_id' 0)).mul_const k
  apply mode_pivot B h he P i (n:=6) (by omega) hQ hdiff hv (by simp [v]) (mul_ne_zero (by norm_num) hk')
  filter_upwards [Iio_mem_nhds (by norm_num : (0:ℝ)<5)] with t ht ht'
  have h₄ : D4 (Q t)=0 := FourCycles.Focus.General.D4_slice _ _ _ _ _
  have h₆ : D6 (Q t)=v t := by
    unfold Q FourCycles.Focus.General.project
    rw [FourCycles.Focus.General.D6_slice]
    unfold v k FourCycles.Focus.General.twist
    ring
  exact ⟨mul_ne_zero (mul_ne_zero (sub_pos.mpr ht).ne' ht') hk',_,⟨h₆ ▸ F6 _ h₄⟩⟩

theorem rank_one (B : Half H) (h : ZeroTrace (field f) p) (he : vel f p=0) :
    Surjective (fderiv ℝ (diag B 1) (f,p)) := by
  exact triangular (fun i => trace_pivot B h he i (by omega))

theorem rank_two (B : Half H) (h : ZeroTrace (field f) p) (he : vel f p=0)
    (P : LyapOrder (field f) p 4) (hf : first f p=0) (hq : second f p≠0) :
    Surjective (fderiv ℝ (diag B 2) (f,p)) := by
  apply triangular
  intro i
  rcases (show i.val=0 ∨ i.val=1 by omega) with hi|hi
  · exact trace_pivot B h he i hi
  exact tilt_pivot B h he P i hi hf (.inl hq)

theorem rank_three (B : Half H) (h : ZeroTrace (field f) p) (he : vel f p=0)
    (P : LyapOrder (field f) p 6) (hf : first f p=0) (hq : second f p=0) (hr : third f p≠0) :
    Surjective (fderiv ℝ (diag B 3) (f,p)) := by
  apply triangular
  intro i
  rcases (show i.val=0 ∨ i.val=1 ∨ i.val=2 by omega) with hi|hi|hi
  · exact trace_pivot B h he i hi
  · exact tilt_pivot B h he P i hi hf (.inr hr)
  exact slice_pivot B h he P i hi hf hq hr

end Chambers.Hopf
