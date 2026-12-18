import SingleMain261
import SingleStream261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Flank.Well
open Chambers.Affine Twin.Pair
variable {v : Well}
theorem afloat {V : ℝ → Well}
    (hc : ∀t∈unitInterval,ContinuousAt (fun s => (V s).p) t ∧ ContinuousAt (fun s => (V s).a) t ∧
      ContinuousAt (fun s => (V s).b) t ∧ ContinuousAt (fun s => (V s).c) t ∧ ContinuousAt (fun s => (V s).g) t)
    (hm : ∀t∈unitInterval,(V t).Stream) : JoinedIn mixed (V 0).boat (V 1).boat := by
  have hv : ContinuousOn (fun s => (V s).boat) unitInterval := by
    intro s hs
    obtain ⟨hp,ha,hb,hc,hg⟩ := hc s hs
    have hw := (hm s hs).toWide
    have hf := hw.sideGap.ne'
    have hd := mul_ne_zero hf hw.step.ne'
    have hn : 2*(V s).b≠0 := mul_ne_zero (by norm_num) hw.left.ne'
    have h₁ : ContinuousAt (fun s => (V s).step) s := by unfold Well.step;fun_prop (disch := exact hn)
    have h₂ : ContinuousAt (fun s => (V s).sideGap) s := by unfold Well.sideGap;fun_prop
    have h₃ : ContinuousAt (fun s => (V s).seed) s := by unfold seed A T;fun_prop
    have h₄ : ContinuousAt (fun s => (V s).tail (V s).seed) s := by unfold tail;fun_prop
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.prodMk _ continuousAt_const
    apply continuousAt_pi.mpr
    intro i;fin_cases i <;> simp [link,twin,Twin.Pair.form,Well.A] <;> fun_prop (disch := assumption)
  apply JoinedIn.ofLine hv rfl rfl
  rintro _ ⟨t,ht,rfl⟩
  exact (hm t ht).inside

theorem Wide.flow (h : v.Wide) {z : ℝ} (hz : z≠0) :
    v.traceSeed z = (z-1)/z*(-v.seed-v.A*z) := by
  unfold traceSeed; rw [v.trace_at h.unit];unfold seed;field_simp;ring

theorem Inlet.fails (h : v.Inlet) (hd : v.A*v.a< -v.seed)
    (hc : v.seed<v.A*v.c ∨ 4*v.indexN≤v.traceSeed (-v.b)^2) : v.Stream := by
  have ha := zero_lt_one.trans h.right
  have he := neg_neg_of_pos (h.left.trans h.lower)
  refine ⟨h,?_,?_⟩
  · rw [h.toWide.flow ha.ne']
    exact mul_pos (div_pos (sub_pos.mpr h.right) ha) (sub_pos.mpr hd)
  rcases hc with hc|hc
  · left;rw [h.toWide.flow he.ne]
    exact mul_pos (div_pos_of_neg_of_neg (by linarith only [he]) he) (by linarith only [hc])
  exact .inr hc
end Chambers.Flank.Well