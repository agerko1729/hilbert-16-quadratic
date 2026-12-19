import SkiesWillowChoose261
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Skies.Median.Haven.Willow
open Ascend.Motion (col travel)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D:E→ℝ} {x:E}
structure Fix (D : E → ℝ) (x v a : E) where
  f : E × ℝ → ℝ
  reg : ContDiffAt ℝ 2 f (x,0)
  start : ∀ᶠ u in 𝓝 x, f (u,0)=0
  level : ∀ᶠ z in 𝓝 (x,(0:ℝ)), D (travel v a f z)=D z.1

theorem fix [CompleteSpace E] (h : ContDiffAt ℝ 2 D x) (v a : E) (ha : col D a x≠0) : Nonempty (Fix D x v a) := by
  let B := E × ℝ
  let x₀ : B := (x,0)
  let L (q : B × ℝ) := q.1.1 + q.1.2 • v + q.2 • a
  let H (q : B × ℝ) := D (L q)-D q.1.1
  have hx₀ : L (x₀,0)=x := by simp [L,x₀]
  have hc : ContDiffAt ℝ 2 H (x₀,0) := by
    have hL : ContDiff ℝ 2 L := by unfold L B;fun_prop
    have hd := h
    have h₁ : ContDiffAt ℝ 2 D (L (x₀,0)) := by rwa [hx₀]
    exact (h₁.comp _ hL.contDiffAt).sub (hd.comp (x₀,0) (contDiffAt_fst.fst))
  have hn : (2 : WithTop ℕ∞)≠0 := by simp
  have hb : H (x₀,0)=0 := by simp [H,hx₀,x₀]
  have hv : fderiv ℝ H (x₀,0) (0,1)≠0 := by
    have hk : HasDerivAt (fun t : ℝ => (x₀,t)) (0,1) 0 :=
      (hasDerivAt_const (0:ℝ) x₀).prodMk (hasDerivAt_id' 0)
    have hh := (hc.differentiableAt hn).hasFDerivAt.comp_hasDerivAt 0 hk
    have hd : HasDerivAt (fun t : ℝ => x+t • a) a 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const a).const_add x
    have hD := ((h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)).sub_const (D x)
    have he : HasDerivAt (fun t : ℝ => D (x+t • a)-D x) (fderiv ℝ H (x₀,0) (0,1)) 0 := by
      simpa only [Function.comp_def,H,L,x₀,id_eq,zero_smul,add_zero] using hh
    rw [he.unique hD]
    exact ha
  have hi : (fderiv ℝ H (x₀,0) ∘L .inr ℝ B ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hv),?_⟩
    ext
    simp
  refine ⟨⟨hc.implicitFunction hn hi,(hc.contDiffAt_implicitFunction hn hi) ,?_,?_⟩⟩
  · have hf : ContinuousAt (fun z : E => ((z,(0:ℝ)),(0:ℝ))) x := by fun_prop
    filter_upwards [hf.eventually (hc.eventually_apply_eq_iff_implicitFunction hn hi)] with z hz
    apply hz.mp
    rw [hb]
    simp [H,L]
  filter_upwards [hc.eventually_apply_implicitFunction hn hi] with z hz
  rw [hb] at hz
  exact sub_eq_zero.mp hz

namespace Fix
variable {v a : E} (g : Fix D x v a)

def path := travel v a g.f
theorem begins : ∀ᶠ w in 𝓝 x, g.path (w,0)=w := by
  filter_upwards [g.start] with w hw
  simp [path,travel,hw]
theorem origin : g.path (x,0)=x := g.begins.self_of_nhds
theorem smooth : ContDiffAt ℝ 2 g.path (x,0) := by
  have hc:=g.reg
  unfold path travel
  fun_prop

theorem velocity (h : ContDiffAt ℝ 2 D x) (ha : col D a x≠0) :
    HasDerivAt (fun t => g.path (x,t)) (v - (col D v x / col D a x) • a) 0 := by
  let f (t : ℝ) := g.f (x,t)
  have hd : DifferentiableAt ℝ f 0 := (g.reg.differentiableAt (by norm_num)).comp 0
    ((differentiableAt_const x).prodMk differentiableAt_id)
  have hh : HasDerivAt (fun t => g.path (x,t)) (v + deriv f 0 • a) 0 := by
    simpa only [path,travel,f,one_smul,id_eq] using
      (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x).fun_add (hd.hasDerivAt.smul_const a)
  have h₀ : (fun t => D (g.path (x,t))) =ᶠ[𝓝 (0:ℝ)] fun _ => D x :=
    (continuousAt_const.prodMk continuousAt_id).eventually g.level
  have he := ((h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq _ hh g.origin.symm).unique
    ((hasDerivAt_const 0 (D x)).congr_of_eventuallyEq h₀)
  have hf : deriv f 0 = -(col D v x / col D a x) := by
    rw [←neg_div,eq_div_iff ha]
    simp only [map_add,map_smul,smul_eq_mul] at he
    unfold col
    linarith only [he]
  simpa only [hf,neg_smul,sub_eq_add_neg] using hh

end Fix
end Chambers.Skies.Median.Haven.Willow

