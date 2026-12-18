import BinestFinish261

/-! Connectedness of each of the three regular rectangular
sectors with two occupied marks. -/
open Set
noncomputable section
namespace Chambers.Binest
open Data
namespace Simul
variable {w u : Data}

theorem base_path (hw : w.Valid w.right) (hu : u.Valid u.right) (he : Same w u) :
    JoinedIn twin (base w.q) (base u.q) := by
  let Q := mix w.q u.q
  have h₀ (t : ℝ) (ht : t ∈ unitInterval) : 1+2*Q t ≠ 0 := by
    rw [show 1+2*Q t=mix w.P u.P t by unfold P Q mix;ring]
    by_cases hn : w.P<0
    · exact (below hn (he.2.mp hn) ht).ne
    have hh := lt_of_le_of_ne (le_of_not_gt hn) (left_ne_zero_of_mul hw.orient.ne').symm
    have hh' := lt_of_le_of_ne (le_of_not_gt (mt he.2.mpr hn)) (left_ne_zero_of_mul hu.orient.ne').symm
    exact (above hh hh' ht).ne'
  have h₁ : ∀ t ∈ unitInterval, ContinuousAt Q t := fun _ _ => (blending _ _).continuousAt
  have h₂ : ∀ t ∈ unitInterval, ContinuousAt (fun _ : ℝ => (1:ℝ)) t := fun _ _ => continuousAt_const
  rcases hw.shape with hq|hq
  · have hz := he.1.mp hq.1
    have hn : ∀ t ∈ unitInterval, Q t < 0 := fun _ ht => below hq.1 hz ht
    let M := fun t => high (Q t)
    have h₃ : ∀ t ∈ unitInterval, ContinuousAt M t := by
      intro t ht
      have hd := (factor (hn t ht)).ne'
      have hc := h₁ t ht
      unfold M high bound
      fun_prop (disch := assumption)
    have hs := journey Q (fun _ => 1) M M h₁ h₂ h₃ h₃
      (fun t ht => ⟨zero_lt_one,tall (hn t ht),h₀ t ht⟩)
    simpa [base,middle,hq.1,hz,M,Q,start,finish] using hs
  have hz := hu.shape.resolve_left (fun h => hq.1.not_gt (he.1.mpr h.1))
  have hh : ∀ t ∈ unitInterval, ContinuousAt (fun _ : ℝ => (1/2:ℝ)) t := fun _ _ => continuousAt_const
  have hs := journey Q (fun _ => 1) (fun _ => 1/2) (fun _ => 1/2) h₁ h₂ hh hh
    (fun t ht => ⟨zero_lt_one,short (above hq.1 hz.1 ht) (below hq.2 hz.2 ht),h₀ t ht⟩)
  simpa [base,middle,hq.1.not_gt,hz.1.not_gt,Q,start,finish] using hs

theorem weak_path (hw : w.Valid w.right) (hu : u.Valid u.right)
    (ha : w.rise=w.fall) (hb : u.rise=u.fall) (he : Same w u) :
    JoinedIn twin (w,w.right) (u,u.right) := by
  obtain ⟨a,r,s,hg,hg'⟩ := express hw ha
  obtain ⟨b,x,y,hj,hj'⟩ := express hu hb
  rw [←hg',←hj']
  exact (hg.to_base.trans (base_path hw hu he)).trans hj.to_base.symm
end Simul

theorem band_path {w u : Data} {t s : ℝ} (h : w.Band t) (h' : u.Band s) (he : Same w u) :
    JoinedIn slab (w,t) (u,s) := by
  obtain ⟨v,hv,ha,h₁⟩ := h.to_weak
  obtain ⟨z,hz,hb,h₂⟩ := h'.to_weak
  have hv' : v.Band v.right := h₁.target_mem
  have hz' : z.Band z.right := h₂.target_mem
  have hm := Simul.weak_path hv'.valid hz'.valid ha hb ((hv.symm.trans he).trans hz)
  exact (h₁.trans (hm.mono (twin_side.trans side_slab))).trans h₂.symm

theorem sector {w u : Data} {t s : ℝ} (h : w.Band t) (h' : u.Band s) (he : Same w u)
    (hw : w.F t ∈ U) (hu : u.F s ∈ U) : JoinedIn U (w.F t) (u.F s) :=
  strong_path (band_path h h' he) hw hu
end Chambers.Binest
