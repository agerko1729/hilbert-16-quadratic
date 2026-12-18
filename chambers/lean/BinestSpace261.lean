import BinestBand261
import WeakRetain261

/-! Coordinates for continuous deformations within the enlarged sector. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Binest.Data
open Chambers.Affine

def coords (w : Data) := (w.q,w.A,w.X,w.B,w.Y)
instance : TopologicalSpace Data := TopologicalSpace.induced coords inferInstance
theorem continuous_coords : Continuous coords := continuous_induced_dom

@[fun_prop] theorem continuous_q : Continuous q := continuous_coords.fst
@[fun_prop] theorem continuous_A : Continuous A := continuous_coords.snd.fst
@[fun_prop] theorem continuous_X : Continuous X := continuous_coords.snd.snd.fst
@[fun_prop] theorem continuous_B : Continuous B := continuous_coords.snd.snd.snd.fst
@[fun_prop] theorem continuous_Y : Continuous Y := continuous_coords.snd.snd.snd.snd
@[fun_prop] theorem cont_mk {T : Type*} [TopologicalSpace T] {q A X B Y : T → ℝ}
    (u : Continuous q) (a : Continuous A) (x : Continuous X) (b : Continuous B) (y : Continuous Y) :
    Continuous (fun t => mk (q t) (A t) (X t) (B t) (Y t)) :=
  continuous_induced_rng.mpr (u.prodMk (a.prodMk (x.prodMk (b.prodMk y))))

@[fun_prop] theorem continuous_P : Continuous P := by unfold P;fun_prop
@[fun_prop] theorem continuous_C : Continuous C := by unfold C;fun_prop
@[fun_prop] theorem continuous_D : Continuous D := by unfold D;fun_prop
@[fun_prop] theorem continuous_E : Continuous E := by unfold E;fun_prop
@[fun_prop] theorem continuous_J : Continuous J := by unfold J;fun_prop
@[fun_prop] theorem continuous_rise : Continuous rise := by unfold rise;fun_prop
@[fun_prop] theorem continuous_fall : Continuous fall := by unfold fall;fun_prop
@[fun_prop] theorem continuous_half : Continuous half := by unfold half;fun_prop
@[fun_prop] theorem continuous_slope : Continuous slope := by unfold slope;fun_prop
@[fun_prop] theorem continuous_left : Continuous left := by unfold left;fun_prop
@[fun_prop] theorem continuous_right : Continuous right := by unfold right;fun_prop
@[fun_prop] theorem continuous_F : Continuous (fun x : Data × ℝ => x.1.F x.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [form,Chart.rect] <;> fun_prop

variable {w : Data} {t : ℝ}
theorem Roots.cont_a (h : w.Roots) : ContinuousAt a w := by
  exact continuous_A.neg.continuousAt.prodMk (continuousAt_const.div continuous_A.neg.continuousAt
    (neg_ne_zero.mpr h.A.ne'))
theorem Roots.cont_b (h : w.Roots) : ContinuousAt b w :=
  continuous_B.continuousAt.prodMk (continuousAt_const.div continuous_B.continuousAt h.B.ne')

theorem Roots.near (h : w.Roots) : ∀ᶠ v in 𝓝 w, v.Roots := by
  have h₁ : Continuous (fun v : Data => v.q*(v.A-v.X)) := by fun_prop
  have h₂ : Continuous (fun v : Data => v.q*(v.B-v.Y)) := by fun_prop
  filter_upwards [(continuous_A.tendsto w).eventually (lt_mem_nhds h.A),
    (continuous_B.tendsto w).eventually (lt_mem_nhds h.B),
    (continuous_X.tendsto w).eventually (lt_mem_nhds h.X),
    (continuous_Y.tendsto w).eventually (lt_mem_nhds h.Y),
    (h₁.tendsto w).eventually (lt_mem_nhds h.L),
    (h₂.tendsto w).eventually (lt_mem_nhds h.R)] with v a b x y l r
  exact ⟨a,b,x,y,l,r⟩

theorem Valid.near (h : w.Valid t) : ∀ᶠ v in 𝓝 (w,t), v.1.Valid v.2 := by
  have h₀ : Continuous (fun v : Data × ℝ => v.1.P*v.2) := by fun_prop
  have h₁ : Continuous (fun v : Data × ℝ => v.2^2+4*(1-v.1.q)*v.1.C) := by fun_prop
  have h₂ := (continuous_q.comp continuous_fst).tendsto (w,t)
  have hh : ∀ᶠ v in 𝓝 (w,t), v.1.region v.2 := by
    rcases h.shape with hp|hp
    · filter_upwards [h₂.eventually (gt_mem_nhds hp.1),(h₁.tendsto (w,t)).eventually (gt_mem_nhds hp.2)] with v a b
      exact .inl ⟨a,b⟩
    filter_upwards [h₂.eventually (lt_mem_nhds hp.1),h₂.eventually (gt_mem_nhds hp.2)] with v a b
    exact .inr ⟨a,b⟩
  filter_upwards [(continuous_fst.tendsto (w,t)).eventually h.roots.near,hh,
    (h₀.tendsto (w,t)).eventually (lt_mem_nhds h.orient)] with v ha hr ho
  exact ⟨ha,hr,ho⟩

end Chambers.Binest.Data
