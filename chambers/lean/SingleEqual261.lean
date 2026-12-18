import SingleSign261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Flank.Well
open Chambers.Affine Twin.Pair
variable {v : Well}
theorem sailing {V : ℝ → Well}
    (hc : ∀t∈unitInterval,ContinuousAt (fun s => (V s).p) t ∧ ContinuousAt (fun s => (V s).a) t ∧
      ContinuousAt (fun s => (V s).b) t ∧ ContinuousAt (fun s => (V s).c) t ∧ ContinuousAt (fun s => (V s).g) t)
    (hm : ∀t∈unitInterval,(V t).Wide ∧ (V t).boat∈mixed) : JoinedIn mixed (V 0).boat (V 1).boat := by
  have hv : ContinuousOn (fun s => (V s).boat) unitInterval := by
    intro s hs
    obtain ⟨hp,ha,hb,hc,hg⟩ := hc s hs
    have hw := (hm s hs).1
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
  exact (hm t ht).2


def swell (w:Well) (t:ℝ) : Well := {w with c:=w.c+t*w.g}
theorem initial_swell (w:Well) : w.swell 0=w := by simp [swell]
theorem Inlet.swell (h:v.Inlet) (ht:v.traceSeed v.a=0) (hp:0<v.A) :
    ∀ᶠ t in 𝓝 (0:ℝ),0<t → (v.swell t).Stream := by
  let W:=v.swell
  have he : W 0=v := v.initial_swell
  have hr : 1+(W 0).c≠0 := by rw [he];exact (add_pos zero_lt_one (h.left.trans h.lower)).ne'
  have hm : Continuous (fun s => (W s).c) := by unfold W Well.swell;fun_prop
  have hs : Continuous (fun s => (W s).seed) := by unfold seed A T W Well.swell;fun_prop
  have hw : Continuous (fun s => (W s).width) := by unfold width W Well.swell;fun_prop
  have hb : Continuous (fun s => (W s).barrier) := by unfold barrier seed A T W Well.swell;fun_prop
  have hc : ContinuousAt (fun s => (W s).score) 0 := by
    unfold score testScore A T W Well.swell
    dsimp;fun_prop (disch := exact hr)
  filter_upwards [hm.continuousAt.eventually_const_lt (show v.b<(W 0).c by rw [he];exact h.lower),
    (hs.pow 2).continuousAt.eventually_lt hw.continuousAt (show (W 0).seed^2<(W 0).width by rw [he];exact h.gap),
    hb.continuousAt.eventually_const_lt (he.symm ▸ h.other),hc.eventually_const_lt (he.symm ▸ h.merit)]
    with t h₁ h₂ h₃ h₄ hk
  have hh : (W t).Inlet := ⟨⟨h.pos,h.unit,h.right,h.left,h₁⟩,h₂,h₃,h₄⟩
  have ha := zero_lt_one.trans h.right
  rw [h.toWide.flow ha.ne'] at ht
  have hv := (mul_eq_zero.mp ht).resolve_left (div_pos (sub_pos.mpr h.right) ha).ne'
  have hi : (W t).seed=v.seed-t*v.p := by
    rcases (unit_iff _).mp h.unit with e|e <;>simp [W,Well.swell,seed,A,T,e] <;>ring
  have hd : (W t).A*(W t).a< -(W t).seed := by
    rw [hi];change v.A*v.a< -(v.seed-t*v.p)
    linarith only [hv,mul_pos hk h.pos]
  exact hh.fails hd (.inl ((neg_pos.mp ((mul_pos hp ha).trans hd)).trans
      (mul_pos hp (hh.left.trans hh.lower))))

theorem Inlet.flat (h:v.Inlet) (ht:v.traceSeed v.a=0) (hp:0<v.A) (hu:v.boat∈mixed) :
    JoinedIn mixed v.boat Twin.Branch.Mixed.stop := by
  obtain ⟨r,hr,hc⟩ := Metric.eventually_nhds_iff.mp (h.swell ht hp)
  let W:=fun t:ℝ=>v.swell (t*(r/2))
  have he : W 0=v := by simp [W,initial_swell]
  have hs (t:ℝ) (ht:0<t) (hl:t≤1) : (W t).Stream := by
    have h' := mul_pos ht (half_pos hr)
    exact hc (by rw [Real.dist_eq,sub_zero,abs_of_pos h'];exact (mul_le_of_le_one_left (half_pos hr).le hl).trans_lt (half_lt_self hr)) h'
  have hh := sailing (V:=W) (fun _ _ => ⟨continuousAt_const,continuousAt_const,continuousAt_const,
      by unfold W Well.swell;fun_prop,continuousAt_const⟩) (fun t ht => by
        rcases ht.1.eq_or_lt with rfl|hv
        · rw [he];exact ⟨h.toWide,hu⟩
        exact ⟨(hs _ hv ht.2).toWide,(hs _ hv ht.2).inside⟩)
  rw [he] at hh
  exact hh.trans (Twin.Branch.Mixed.stream (hs 1 zero_lt_one le_rfl))
end Chambers.Flank.Well