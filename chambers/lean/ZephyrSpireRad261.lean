import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith

/-! Slope bounds for a function with negative second or positive third derivative. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.Dune.Zephyr.Tidepool
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F:E×ℝ→ℝ}
  {w d: E} {x y r s t a b c:ℝ} {f:ℝ→ℝ}
namespace Spire
def dr (F:E×ℝ→ℝ) (p:E×ℝ):=deriv (fun x=>F (p.1,x)) p.2
lemma sectionD (h:DifferentiableAt ℝ F (w,x)):HasDerivAt (fun y=>F (w,y)) (fderiv ℝ F (w,x) (0,1)) x:=
  h.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
lemma analytic (h:AnalyticAt ℝ F (w,x)):AnalyticAt ℝ (dr F) (w,x):=by
  have hi:ContDiffAt ℝ ω (fun z=>fderiv ℝ F z (0,1)) (w,x):=
    h.fderiv.contDiffAt.clm_apply contDiffAt_const
  apply hi.analyticAt.congr
  filter_upwards [h.eventually_analyticAt] with p hp
  exact (sectionD hp.differentiableAt).deriv.symm
lemma changeD (h:DifferentiableAt ℝ F (w+t • d,x)):
    HasDerivAt (fun s=>F (w+s • d,x)) (fderiv ℝ F (w+t • d,x) (d,0)) t:=by
  have he:=(((hasDerivAt_id' t).smul_const d).const_add w).prodMk (hasDerivAt_const t x)
  rw [one_smul] at he
  exact h.hasFDerivAt.comp_hasDerivAt t he
lemma mean (h:∀x∈Icc a b,DifferentiableAt ℝ f x) (ht:a<b):∃s∈Ioo a b,f b-f a=deriv f s*(b-a):=by
  obtain ⟨c,hc,he⟩:=exists_deriv_eq_slope f ht (fun _ h'=>(h _ h').continuousAt.continuousWithinAt)
    (fun _ h'=>(h _ ⟨h'.1.le,h'.2.le⟩).differentiableWithinAt)
  exact ⟨c,hc,((eq_div_iff (sub_pos.mpr ht).ne').mp he).symm⟩
lemma drift (ht:0<t) (h:∀s∈Icc 0 t,DifferentiableAt ℝ F (w+s • d,r) ∧ fderiv ℝ F (w+s • d,r) (d,0)<c):
    F (w+t • d,r)-F (w,r)<c*t:=by
  obtain ⟨s,hs,he⟩:=mean (f:=fun s=>F (w+s • d,r)) (fun _ hu=>(changeD (h _ hu).1).differentiableAt) ht
  obtain ⟨ha,hb⟩:=h s ⟨hs.1.le,hs.2.le⟩
  simp only [zero_smul,add_zero,sub_zero,(changeD ha).deriv] at he
  exact he.trans_lt (mul_lt_mul_of_pos_right hb ht)
lemma cap (h₁:∀x∈Icc a b,DifferentiableAt ℝ f x)
    (h₂:∀x∈Icc a b,DifferentiableAt ℝ (deriv f) x)
    (h₃: (∀x∈Icc a b,deriv f x<0) ∨ ∀x∈Icc a b,0<deriv (deriv f) x)
    (ha:f a≤c) (hb:f b≤c) (hx:x∈Ioo a b):f x≤c:=by
  by_contra! hi
  obtain ⟨u,hu,he⟩:=mean (fun y hy=>h₁ y ⟨hy.1,hy.2.trans hx.2.le⟩) hx.1
  have hp:0<deriv f u:=pos_of_mul_pos_left (he.symm ▸ sub_pos.mpr (ha.trans_lt hi)) (sub_nonneg.mpr hx.1.le)
  rcases h₃ with h₃|h₃
  · exact hp.asymm (h₃ _ ⟨hu.1.le,(hu.2.trans hx.2).le⟩)
  obtain ⟨v,hv,he⟩:=mean (fun y hy=>h₁ y ⟨hx.1.le.trans hy.1,hy.2⟩) hx.2
  have hn:deriv f v<0:=neg_of_mul_neg_left (he.symm ▸ sub_neg.mpr (hb.trans_lt hi)) (sub_nonneg.mpr hx.2.le)
  obtain ⟨z,hz,he⟩:=mean (fun y hy=>h₂ y ⟨hu.1.le.trans hy.1,hy.2.trans hv.2.le⟩) (hu.2.trans hv.1)
  have he':=mul_pos (h₃ z ⟨(hu.1.trans hz.1).le,(hz.2.trans hv.2).le⟩) (sub_pos.mpr (hu.2.trans hv.1))
  linarith only [he',he,hp,hn]
end Spire
end Chambers.Ascend.Dune.Zephyr.Tidepool
