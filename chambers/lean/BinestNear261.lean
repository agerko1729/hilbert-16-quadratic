import BinestSpace261

/-! Near a point of the enlarged sector, on the strict side
of both trace walls, the two hyperbolic nests exist. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Binest.Data
open Chambers.Affine

theorem near_at {f : Coeff} {p : Plane} {s : ℝ}
    (h : Tests.At f p) (hn : ¬neutral f) (hp : Tests.Signed (field f) p s)
    (hw : tr f p=0 → s*Hopf.first f p < 0) :
    ∀ᶠ v in 𝓝 (f,p), vel v.1 v.2 = 0 → 0 < s*tr v.1 v.2 → Tests.Present (field v.1) v.2 := by
  rcases h.showUp with hz|⟨G,hG,he⟩
  · rw [field_trace] at hz
    have hr := hw hz
    obtain ⟨R,hR,hl⟩ := Hopf.cubic h.zero hz h.det (right_ne_zero_of_mul hr.ne)
    filter_upwards [hl R hR] with v hv he hpos
    have hc : tr v.1 v.2*Hopf.first f p<0 := by
      rcases mul_pos_iff.mp hpos with h'|h'
      · exact mul_neg_of_pos_of_neg h'.2 (neg_of_mul_neg_right hr h'.1.le)
      exact mul_neg_of_neg_of_pos h'.2 (pos_of_mul_neg_right hr h'.1.le)
    obtain ⟨G,hG,_⟩ := (hv he).2 hc
    exact .inr ⟨G,hG.1.1.1,hG.1.2.2⟩
  have hmem := (hp.member ((field_eval _ _).trans h.zero) hG he).1
  have hocc : 0 < ((field f).nest p).encard := encard_pos.mpr ⟨G,hmem⟩
  filter_upwards [Hopf.nest_in (p:=p) hn isOpen_univ (fun _ _ => subset_univ _)] with v hv he _
  obtain ⟨K,hK⟩ := encard_pos.mp (lt_of_lt_of_le hocc (hv he))
  exact .inr ⟨K,hK.1.1.1.1,hK.1.1.2.2⟩

def strict (w : Data) (t : ℝ) := 0 < w.slope*(t-w.left) ∧ 0 < w.slope*(t-w.right)
variable {w : Data} {t : ℝ}

theorem Band.full (h : w.Band t) (hu : w.strict t) : w.F t ∈ U :=
  h.strong (sub_ne_zero.mp (right_ne_zero_of_mul hu.1.ne')) (sub_ne_zero.mp (right_ne_zero_of_mul hu.2.ne'))

theorem Band.near (h : w.Band t) : ∀ᶠ v in 𝓝 (w,t), v.1.strict v.2 → v.1.Band v.2 := by
  let s := Tests.Dual.direction (w.chart t)
  have hd := h.dual
  have hr := h.valid.roots
  have hn := hd.no_neutral (fun p => w.marks hr (p:=p))
  have ha := near_at hd.top hn hd.signed.1 hd.top_first
  have hb := near_at hd.bottom hn hd.signed.2 (fun hz => by rw [neg_mul];exact neg_neg_of_pos (hd.bottom_first hz))
  have h₁ : ContinuousAt (fun v : Data × ℝ => (v.1.F v.2,v.1.a)) (w,t) :=
    continuous_F.continuousAt.prodMk (hr.cont_a.comp (f:=Prod.fst) (x:=(w,t)) continuous_fst.continuousAt)
  have h₂ : ContinuousAt (fun v : Data × ℝ => (v.1.F v.2,v.1.b)) (w,t) :=
    continuous_F.continuousAt.prodMk (hr.cont_b.comp (f:=Prod.fst) (x:=(w,t)) continuous_fst.continuousAt)
  have h₃ : Continuous (fun v : Data × ℝ => v.1.slope*s) := by fun_prop
  filter_upwards [h₁.tendsto.eventually ha,h₂.tendsto.eventually hb,
    (h₃.tendsto (w,t)).eventually (lt_mem_nhds h.valid.leaning),h.valid.near] with v a b hh hv he
  have pos (u : ℝ) (hu : 0 < v.1.slope*u) : 0 < s*u := by
    apply pos_of_mul_pos_right (a:=v.1.slope^2) _ (sq_nonneg _)
    linarith only [mul_pos hh hu]
  obtain ⟨l,r,_⟩ := v.1.poles hv.roots v.2
  refine ⟨hv,a l ?_,b r ?_⟩
  · change 0 < s*tr (v.1.F v.2) v.1.a
    rw [rateL _ hv.roots.A.ne',←mul_div_assoc]
    exact div_pos (pos _ he.1) hv.roots.A
  change 0 < -s*tr (v.1.F v.2) v.1.b
  rw [rateR _ hv.roots.B.ne',←mul_div_assoc]
  exact div_pos (by linarith only [pos _ he.2]) hv.roots.B

end Chambers.Binest.Data
