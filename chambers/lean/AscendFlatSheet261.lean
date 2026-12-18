import RootExtract261
import AscendFencePress261

/-! Two divisions in radius on the trace sheet and one
division transverse to the sheet. This gives a fixed-margin
motion valid even for arbitrarily close collapsing roots. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.FlatSheet
open RootsChart
abbrev V := (Plane × ℝ) × ℝ
def origin (a : Plane) : V := ((a,0),0)
def shear : V := (((0,1),0),0)
def line (a : Plane) (t : ℝ) : Plane := (a.1,a.2+t)
@[simp] theorem line_zero (a : Plane) : line a 0=a := by simp [line]
def raise (z : V) (t : ℝ) : V := ((line z.1.1 t,z.1.2),z.2)
theorem raise_eq (z : V) (t : ℝ) : raise z t=z+t • shear := by ext <;> simp [raise,line,shear]
theorem raise_cont : Continuous (fun z : V × ℝ => raise z.1 z.2) := by unfold raise line;fun_prop
@[simp] theorem raise_zero (z : V) : raise z 0=z := by simp [raise]

def F₀ (F : V → ℝ) (v : Plane × ℝ) := F (v,0)
def W (F : V → ℝ) := cut (cut (F₀ F) (fun _ => 0)) (fun _ => 0)
def M (F : V → ℝ) := cut F (fun _ => 0)
def D (F : V → ℝ) (v : V) := W F v.1/M F v

variable {x : Plane} {F : V → ℝ}

theorem W_coeff (a : Plane) (F : V → ℝ) :
    W F (a,0)=coeff 2 (fun r => F ((a,r),0)) := rfl

theorem divided {X : Type} (F : X × ℝ → ℝ) (v : X) (t : ℝ) :
    F (v,t)=F (v,0)+t*cut F (fun _ => 0) (v,t) := by
  by_cases he : t=0
  · simp [he]
  rw [cut,dslope_of_ne _ he,slope_def_field,sub_zero,mul_div_cancel₀ _ he]
  ring

theorem factor (h : ∀ᶠ a in 𝓝 x, ∀ i<2, coeff i (fun r => F ((a,r),0))=0) :
    ∀ᶠ z in 𝓝 (origin x), F z=z.2*M F z+z.1.2^2*W F z.1 := by
  filter_upwards [((continuousAt_fst (p:=origin x)).fst).eventually h] with z hz
  obtain ⟨⟨a,r⟩,d⟩ := z
  have h₀ : F₀ F (a,0)=0 := hz 0 (by decide)
  have h₁ : cut (F₀ F) (fun _ => 0) (a,0)=0 := hz 1 (by decide)
  have hm := divided F (a,r) d
  have he := divided (F₀ F) a r
  have hf := divided (cut (F₀ F) (fun _ => 0)) a r
  rw [hf,h₁,h₀] at he
  change F ((a,r),d)=d*M F ((a,r),d)+r^2*W F (a,r)
  change F ((a,r),d)=F₀ F (a,r)+d*M F ((a,r),d) at hm
  rw [hm,he]
  unfold W;ring

theorem W_smooth (h : Smooth F (origin x)) : Smooth (W F) (x,0) := by
  have hz : Smooth (fun _ : Plane => (0:ℝ)) x := fun n => contDiffAt_const
  have hf : Smooth (F₀ F) (x,0) := fun n =>
    (h n).comp (x,0) (contDiffAt_id.prodMk contDiffAt_const)
  exact cut_smooth (cut_smooth hf hz rfl) hz rfl

theorem M_smooth (h : Smooth F (origin x)) : Smooth (M F) (origin x) :=
  cut_smooth h (fun _ => contDiffAt_const) rfl

theorem raise_deriv (v : V) (t : ℝ) : HasDerivAt (raise v) shear t := by
  rw [show raise v=(fun t => v+t • shear) from funext (raise_eq v)]
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const shear).const_add v

theorem lower (h : Smooth F (origin x)) (hM : 0<M F (origin x))
    (hz : W F (x,0)=0) (hd : deriv (fun t => W F (line x t,0)) 0<0) :
    ∀ᶠ z in 𝓝 (origin x,(0:ℝ)), 0<z.2 → D F (raise z.1 z.2)<D F z.1 := by
  have hW : ContDiffAt ℝ 1 (fun z : V => W F z.1) (origin x) :=
    (W_smooth h 1).comp (f:=Prod.fst) (origin x) contDiffAt_fst
  have hD : ContDiffAt ℝ 1 (D F) (origin x) := hW.div (M_smooth h 1) hM.ne'
  have hr := raise_deriv (origin x) 0
  have ht : DifferentiableAt ℝ (fun z : V => W F z.1) (raise (origin x) 0) := by
    rw [raise_zero];exact hW.differentiableAt (by decide)
  have hu : DifferentiableAt ℝ (M F) (raise (origin x) 0) := by
    rw [raise_zero];exact (M_smooth h 1).differentiableAt (by decide)
  have h₁ := (ht.comp 0 hr.differentiableAt).hasDerivAt
  have h₂ := (hu.comp 0 hr.differentiableAt).hasDerivAt
  have hpos : 0<(M F ∘ raise (origin x)) 0 := by simpa using hM
  have hd' := (h₁.fun_div h₂ hpos.ne').deriv
  have h₀ : deriv (fun t => D F (raise (origin x) t)) 0<0 := by
    change deriv (fun t => D F (raise (origin x) t)) 0=_ at hd'
    rw [hd']
    simp only [Function.comp_apply,raise_zero,show (origin x).1=(x,0) from rfl,hz,zero_mul,sub_zero]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hd hM) (sq_pos_of_pos hM)
  let col := fun w => fderiv ℝ (D F) w shear
  have hv : ContinuousAt col (origin x) := (hD.continuousAt_fderiv (by decide)).clm_apply continuousAt_const
  have he (w : V) (t : ℝ) (hs : ContDiffAt ℝ 1 (D F) (raise w t)) :
      deriv (fun t => D F (raise w t)) t=col (raise w t) :=
    ((hs.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (raise_deriv w t)).deriv
  rw [he _ _ (by rwa [raise_zero]),raise_zero] at h₀
  have hh := (hD.eventually (by simp)).and (hv.eventually_mem (Iio_mem_nhds h₀))
  rw [←raise_zero (origin x)] at hh
  obtain ⟨T,hT,hg⟩ := Motion.duration ((raise_cont.continuousAt (x:=(origin x,0))).eventually hh)
  filter_upwards [continuousAt_fst.eventually hg,continuousAt_snd.eventually_mem (Iio_mem_nhds hT)]
    with z hr hz ht
  have hs (t : ℝ) (ht : t∈Icc 0 T) : deriv (fun t => D F (raise z.1 t)) t<0 := by
    rw [he _ t (hr t ht).1]
    exact (hr t ht).2
  have ha : StrictAntiOn (fun t => D F (raise z.1 t)) (Icc 0 T) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t hh => (differentiableAt_of_deriv_ne_zero (hs t hh).ne).continuousAt.continuousWithinAt)
      (fun t hh => hs t (interior_subset hh))
  simpa only [raise_zero] using ha ⟨le_rfl,hT.le⟩ ⟨ht.le,hz.le⟩ ht

end Chambers.Ascend.FlatSheet
