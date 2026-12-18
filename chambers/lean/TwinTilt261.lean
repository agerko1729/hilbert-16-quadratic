import TwinHighRow261
import DuetTilt261

/-! A quantitative sufficient condition for reaching the nodal component
by shear, valid even when one of the two sources is a focus. -/
open Set
noncomputable section
namespace Chambers.Chart.Tilt
open Chambers.Affine Wheel
variable {f : Coeff} {t : ℝ} {p q : Plane}

def goal (f : Coeff) (t : ℝ) :=
  ∀ p, vel f p = 0 → 0 < tr (move f t) p ∧ 4*det f p ≤ tr (move f t) p ^ 2

theorem all_sources (hf : f ∈ U) (he : profile f = (3,0,2,0)) : Zeros.sources f = zeros f := by
  have hc := Zeros.split_count hf
  simp only [profile,Zeros.counts,Prod.mk.injEq] at he
  exact eq_of_subset_of_ncard_le (fun _ hp => hp.1) (by omega)
    (Zeros.finite (regular_of_mem hf) (simple_of_mem hf))

theorem to_nodes (hf : f ∈ U) (hv : NoOrbit f) (hr : Form f) (he : profile f = (3,0,2,0))
    (hg : goal f t) : JoinedIn U f Twin.Pair.seed.highTop := by
  have hu (p : Plane) (hp : vel f p = 0) : p ∈ Zeros.sources f := (all_sources hf he).superset hp
  let F := fun x => move f (x*t)
  have hc : Continuous F := (cont f).comp (continuous_id.mul_const t)
  have hj : JoinedIn U f (move f t) := by
    refine JoinedIn.ofLine hc.continuousOn (by simp [F,stationary]) (by simp [F]) ?_
    rintro _ ⟨x,hx,rfl⟩
    rcases eq_or_lt_of_le hx.1 with hx0|hx0
    · simpa [F,←hx0,stationary] using hf
    have hpos (p : Plane) (hp : vel f p = 0) : 0 < tr (move f (x*t)) p := by
      have h₀ := (hu p hp).2.2
      have h₁ := (hg p hp).1
      rw [rate hr.1] at h₁ ⊢
      linarith only [mul_pos hx0 h₁,mul_nonneg (sub_nonneg.mpr hx.2) h₀.le]
    refine regular hf hv hr (fun _ p hp => (hu p hp).2.1.le)
      (fun p hp _ => mul_pos (hu p hp).2.2 (hpos _ hp)) ?_
    intro p hp ha
    rw [Node.Focus,trace_jac,determinant_jac,index] at ha
    have ht : tr (move f (x*t)) p < tr (move f t) p := by
      nlinarith only [ha,(hg _ hp).1,(hg _ hp).2,hpos _ hp]
    rw [rate hr.1,rate hr.1] at ht
    have hk : 0 < p.2*t := pos_of_mul_pos_right
      (show 0 < (1-x)*(p.2*t) by linarith only [ht]) (sub_nonneg.mpr hx.2)
    rw [handed,hand (form hr _).1]
    linarith only [mul_pos (hpos _ hp) (mul_pos hx0 hk)]
  have hn : Nonfocal (move f t) := by
    intro p hp
    rw [index]
    exact (hg _ ((fixed _ _).subset hp)).2
  exact hj.trans (Twin.pair_nodal hj.target_mem
    ((profile_eq (mk_eq_of_joined hj.joined_subtype)).symm.trans he) hn)

def missing (f : Coeff) (p : Plane) := (Real.sqrt (4*det f p)-tr f p)/p.2

theorem enough (hr : Rect f) (hd : 0 < det f p) (hp : p.2 ≠ 0)
    (ht : 0 ≤ (t-missing f p)*p.2) :
    0 < tr (move f t) p ∧ 4*det f p ≤ tr (move f t) p^2 := by
  have hb : 0 < 4*det f p := by positivity
  have h : Real.sqrt (4*det f p) ≤ tr (move f t) p := by
    rw [rate hr]
    unfold missing at ht
    rw [sub_mul,div_mul_cancel₀ _ hp] at ht
    linarith only [ht]
  exact ⟨lt_of_lt_of_le (Real.sqrt_pos.mpr hb) h,
    by nlinarith only [Real.sq_sqrt hb.le,Real.sqrt_nonneg (4*det f p),h]⟩

theorem to_nodes_of_overlap (hf : f ∈ U) (hv : NoOrbit f) (hr : Form f)
    (he : profile f = (3,0,2,0)) (hp : vel f p = 0) (hq : vel f q = 0)
    (hy : 0 < p.2) (hy' : q.2 < 0) (hs : missing f p ≤ missing f q) :
    JoinedIn U f Twin.Pair.seed.highTop := by
  have hk : p ≠ q := by intro h; rw [h] at hy; exact hy.not_ge hy'.le
  have hh : ({p,q} : Set Plane) = zeros f := by
    apply eq_of_subset_of_ncard_le _ _ (Zeros.finite (regular_of_mem hf) (simple_of_mem hf))
    · exact insert_subset hp (singleton_subset_iff.mpr hq)
    rw [ncard_pair hk,←all_sources hf he]
    exact (congrArg (fun h : Profile => h.2.2.1) he).le
  apply to_nodes (t:=missing f p) hf hv hr he
  intro v h
  have hm := ((all_sources hf he).superset h).2.1
  rcases mem_insert_iff.mp (hh.superset h) with hv|hv
  · subst v
    exact enough hr.1 hm hy.ne' (by simp)
  rw [mem_singleton_iff] at hv
  subst v
  exact enough hr.1 hm hy'.ne (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hs) hy'.le)

end Chambers.Chart.Tilt
