import SingleMode261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Twin.Branch.Mixed
open Chambers.Affine
open Binest.Simul (mix)
variable {v k A m r u w l B n s y : ℝ}

theorem path (V K a M R U : ℝ → ℝ)
    (hv : ∀t∈unitInterval,ContinuousAt V t ∧ ContinuousAt K t ∧ ContinuousAt a t ∧
      ContinuousAt M t ∧ ContinuousAt R t ∧ ContinuousAt U t)
    (hm : ∀t∈unitInterval,a t≠0 ∧ pair (V t) (K t) (a t) (M t) (R t) (U t)∈Pair.mixed) :
    JoinedIn Pair.mixed (pair (V 0) (K 0) (a 0) (M 0) (R 0) (U 0))
      (pair (V 1) (K 1) (a 1) (M 1) (R 1) (U 1)) := by
  let G := fun t => pair (V t) (K t) (a t) (M t) (R t) (U t)
  have hcont : ContinuousOn G unitInterval := by
    intro t ht
    obtain ⟨hv,hk,ha,hM,hR,hU⟩ := hv t ht
    have h₀ := (hm t ht).1
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.prodMk _ continuousAt_const
    apply continuousAt_pi.mpr
    intro i;fin_cases i <;>simp [wall,F,Pair.form,P] <;>fun_prop (disch := exact h₀)
  apply JoinedIn.ofLine hcont rfl rfl
  rintro _ ⟨t,ht,rfl⟩
  exact (hm t ht).2

def track (A m r B n s t : ℝ) :=
  (Binest.Simul.mix A B t-1+Binest.Simul.mix (2*m*r-(A-1)) (2*n*s-(B-1)) t)/(2*Binest.Simul.mix m n t)

theorem aligned_joins (h : Sector A m r u) (j : Sector B n s y)
    (he : A-1<2*m*r) (hj : B-1<2*n*s)
    (hv : 0<v) (hk : 0<k) (hw : 0<w) (hl : 0<l) :
    JoinedIn Pair.mixed (pair v k A m r u) (pair w l B n s y) := by
  have hm := (h.negative he.le).1
  have hn := (j.negative hj.le).1
  let R := track A m r B n s
  have h₀ : R 0=r := by dsimp [R,track];rw [Binest.Simul.start,Binest.Simul.start,Binest.Simul.start];field_simp [hm.ne];ring
  have h₁ : R 1=s := by dsimp [R,track];rw [Binest.Simul.finish,Binest.Simul.finish,Binest.Simul.finish];field_simp [hn.ne];ring
  have hc (t) (ht:t∈unitInterval) : ContinuousAt R t := by
    have hu := (mul_neg_of_pos_of_neg (by norm_num : (0:ℝ)<2) (Binest.Simul.below hm hn ht)).ne
    exact (((Binest.Simul.blending A B).continuousAt.sub continuousAt_const).add (Binest.Simul.blending _ _).continuousAt).div
      (continuousAt_const.mul (Binest.Simul.blending _ _).continuousAt) hu
  have hp := path (Binest.Simul.mix v w) (Binest.Simul.mix k l) (Binest.Simul.mix A B) (Binest.Simul.mix m n) R (Binest.Simul.mix u y) (fun t ht =>
    ⟨(Binest.Simul.blending _ _).continuousAt,(Binest.Simul.blending _ _).continuousAt,(Binest.Simul.blending _ _).continuousAt,
    (Binest.Simul.blending _ _).continuousAt,hc t ht,(Binest.Simul.blending _ _).continuousAt⟩) (fun t ht => by
      have hd := Binest.Simul.below hm hn ht
      have ha := Binest.Simul.above h.width j.width ht
      have hb := Binest.Simul.above (sub_pos.mpr he) (sub_pos.mpr hj) ht
      have hq := mul_neg_of_pos_of_neg (by norm_num : (0:ℝ)<2) hd
      have hr : R t<0 := div_neg_of_pos_of_neg (add_pos (sub_pos.mpr ha) hb) hq
      have hu : Binest.Simul.mix A B t < Binest.Simul.mix u y t := by
        have hh := Binest.Simul.above (sub_pos.mpr h.scale) (sub_pos.mpr j.scale) ht
        unfold Binest.Simul.mix at *;linarith only [hh]
      have hs : (Binest.Simul.mix m n t)^2<Binest.Simul.mix u y t := by
        have hh := Binest.Simul.above (sub_pos.mpr h.roots) (sub_pos.mpr j.roots) ht
        have hi := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg (m-n))
        unfold Binest.Simul.mix at *;nlinarith only [hh,hi]
      have hh : Binest.Simul.mix A B t-1<2*Binest.Simul.mix m n t*R t := by
        unfold R track
        rw [mul_div_cancel₀ _ hq.ne]
        linarith only [hb]
      exact ⟨(zero_lt_one.trans ha).ne',aligned_mem (automatic ha hu hs hd hr hh.le)
        (Binest.Simul.above hv hw ht) (Binest.Simul.above hk hl ht) hh⟩)
  simpa only [Binest.Simul.start,Binest.Simul.finish,h₀,h₁] using hp
end Chambers.Twin.Branch.Mixed