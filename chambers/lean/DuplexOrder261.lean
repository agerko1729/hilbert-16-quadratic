import DuplexFan261

/-! Straddling two neighboring critical levels would produce
three distinct closed orbits on the moving section. -/
open Set
noncomputable section
namespace Chambers.Fence.Two.Crest
variable {f g h : ℝ → ℝ} {L R x y z A : ℝ} {P : Prop}

theorem Draw.order (H : Draw f g h L R) (ht : Trend h L R P) (hx : x∈Icc L R) (hy : y∈Icc L R)
    (he : g x=0) (hf : g y=0) (hxy : x<y) : P ∧ f y<f x := by
  obtain ⟨v,hv,h₂⟩ := mean H.second hx.1 hy.2 hxy
  have hh : h v=0 := by
    rw [he,hf,sub_self] at h₂
    exact (mul_eq_zero.mp h₂.symm).resolve_left (sub_pos.mpr hxy).ne'
  have hk : v∈Icc L R := ⟨hx.1.trans hv.1.le,hv.2.le.trans hy.2⟩
  rcases ht with ht|ht|⟨hp,ht⟩
  · exact ((ht _ hk).ne' hh).elim
  · exact ((ht _ hk).ne hh).elim
  obtain ⟨u,hu,h₁⟩ := mean H.first hx.1 hy.2 hxy
  have hg : g u<0 := by
    rcases le_total u v with hl|hr
    · obtain ⟨w,hw,h₃⟩ := mean H.second hx.1 (hu.2.le.trans hy.2) hu.1
      have hs := ht ⟨hx.1.trans hw.1.le,hw.2.le.trans (hu.2.le.trans hy.2)⟩ hk (hw.2.trans_le hl)
      linarith only [he,h₃,mul_neg_of_pos_of_neg (sub_pos.mpr hu.1) (hs.trans_eq hh)]
    obtain ⟨w,hw,h₃⟩ := mean H.second (hx.1.trans hu.1.le) hy.2 hu.2
    have hs := ht hk ⟨(hx.1.trans hu.1.le).trans hw.1.le,hw.2.le.trans hy.2⟩ (hr.trans_lt hw.1)
    linarith only [hf,h₃,mul_pos (sub_pos.mpr hu.2) (hh.symm.trans_lt hs)]
  exact ⟨hp,sub_neg.mp (h₁.trans_lt (mul_neg_of_pos_of_neg (sub_pos.mpr hxy) hg))⟩

def Trisect (f : ℝ → ℝ) (L R A : ℝ) :=
  ∃x y z, L<x ∧ x<y ∧ y<z ∧ z<R ∧ f x=A ∧ f y=A ∧ f z=A

theorem Draw.straddle (H : Draw f g h L R) (ht : Trend h L R P) (hh : P → f L<A ∧ A<f R)
    (hx : x∈Icc L R) (hy : y∈Icc L R) (he : g x=0) (hf : g y=0)
    (hu : A<f x) (hl : f y<A) : Trisect f L R A := by
  have hv : x<y := by
    rcases lt_trichotomy x y with ha|ha|ha
    · exact ha
    · exact ((hl.trans hu).ne (congrArg f ha.symm)).elim
    exact (lt_asymm (hl.trans hu) (H.order ht hy hx hf he ha).2).elim
  obtain ⟨ha,hb⟩ := hh (H.order ht hx hy he hf hv).1
  have hc {u v : ℝ} (hu : L≤u) (hv : v≤R) : ContinuousOn f (Icc u v) :=
    fun z hz => (H.first _ ⟨hu.trans hz.1,hz.2.trans hv⟩).continuousAt.continuousWithinAt
  obtain ⟨u,hu',he'⟩ := intermediate_value_Ioo hx.1 (hc le_rfl hx.2) ⟨ha,hu⟩
  obtain ⟨v,hv',hf'⟩ := intermediate_value_Ioo' hv.le (hc hx.1 hy.2) ⟨hl,hu⟩
  obtain ⟨w,hw,hg⟩ := intermediate_value_Ioo hy.2 (hc hy.1 le_rfl) ⟨hl,hb⟩
  exact ⟨u,v,w,hu'.1,hu'.2.trans hv'.1,hv'.2.trans hw.1,hw.2,he',hf',hg⟩

theorem Draw.region (H : Draw f g h L R) (ht : Trend h L R P) (hh : P → f L<A ∧ A<f R)
    (hne : ∀u∈Icc L R,g u=0 → f u≠A) (htwo : ¬Trisect f L R A) :
    (∀u∈Icc L R,g u=0 → f u<A) ∨
      ((∃x∈Icc L R,g x=0 ∧ A<f x) ∧ ∀u∈Icc L R,g u=0 → A<f u) := by
  by_cases he : ∃x∈Icc L R,g x=0 ∧ A<f x
  · refine .inr ⟨he,fun u hu hz => (le_of_not_gt ?_).lt_of_ne (hne _ hu hz).symm⟩
    obtain ⟨x,hx,hx',hx''⟩ := he
    exact fun hl => htwo (H.straddle ht hh hx hu hx' hz hx'' hl)
  exact .inl (fun u hu hz => (le_of_not_gt (fun hl => he ⟨u,hu,hz,hl⟩)).lt_of_ne (hne _ hu hz))
end Chambers.Fence.Two.Crest