import ChartOrder261

/-! Continuation of finite labels read off in distinguished coordinates. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Chart
open Chambers.Affine
variable {f g : Coeff} {s : ℝ} {M : Matrix2} {u p : Plane}

theorem profile_constant : IsLocallyConstant (fun a : ↥U => profile a) := by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro a
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).1 angularTag_locallyConstant a,
    (IsLocallyConstant.iff_eventually_eq _).1 counts_constant a] with b hb hc
  simp [profile,hb,hc]

theorem transform_spec (hf : f ∈ U) (ht : angularTag f = 3) (hl : leadingTag f ≠ -2) :
    transform f ∈ U ∧ profile (transform f) = profile f ∧ leadingTag (transform f) = leadingTag f := by
  obtain ⟨M,u,hd,hp,hj⟩ := normalize hf ht hl
  have h := mk_eq_of_joined hj.joined_subtype
  exact ⟨hp.regular.mpr hf,(profile_eq h).symm,(tags_eq h).2.symm⟩

theorem transform_rigid (hf : f ∈ U) (h : Form f) :
    ∃ s : ℝ, 0 < s ∧ Pushes (scale s) 0 f (transform f) ∧ transform f 6 = s*f 6 := by
  have ht := h.infty.2
  have hl : leadingTag f ≠ -2 := by rcases h.tags with h|h <;> omega
  obtain ⟨M,u,hd,hp,hj⟩ := normalize hf ht hl
  have hh := (transform_spec hf ht hl).2.2
  obtain ⟨s,hs,rfl,rfl,he⟩ := rigid h (form hf ht hl) hp hh.symm hd
  exact ⟨s,hs,hp,he⟩

theorem mark_push (h : Pushes M u f g) : act M p + u ∈ marks g ↔ p ∈ marks f := by
  unfold marks; simp only [mem_ofPred_eq]
  rw [(h.eigenvalues _).2]
  change (vel g _ = 0 ∧ _) ↔ (vel f p = 0 ∧ _)
  rw [h.forward]
  exact and_congr_left fun _ => ⟨fun he => by
    rw [←inv_act M (vel f p) h.nonsingular,he,act_zero],fun he => by rw [he,act_zero]⟩

theorem scale_marks (h : Pushes (scale s) 0 f g) (p : Plane) :
    act (scale s) p ∈ marks g ↔ p ∈ marks f := by
  simpa using mark_push (p:=p) h

theorem product_push (h : Pushes (scale s) 0 f g) (p : Plane) :
    (act (scale s) p).1 * tr g (act (scale s) p) = p.1 * tr f p := by
  have he := (h.eigenvalues p).1
  rw [add_zero] at he
  rw [he,scale_act]

structure Label (P : Profile → Prop) (tag : Coeff → ℕ) : Prop where
  supported : ∀ f ∈ U, P (profile f) → angularTag f = 3 ∧ leadingTag f ≠ -2
  local_eq : ∀ f ∈ U, P (profile f) → Form f → ∀ᶠ g in 𝓝 f, tag g = tag f
  scale_eq : ∀ f g s, 0 < s → Pushes (scale s) 0 f g → g 6 = s*f 6 → tag g = tag f

variable {P : Profile → Prop} {tag : Coeff → ℕ}
open Classical in
def color (P : Profile → Prop) (tag : Coeff → ℕ) (f : Coeff) : ℕ :=
  if P (profile f) then tag (transform f) else 0

theorem Label.persists (h : Label P tag) : IsLocallyConstant (fun a : ↥U => color P tag a) := by
  classical
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro a
  have hp := (IsLocallyConstant.iff_eventually_eq _).1 profile_constant a
  by_cases ha : P (profile a)
  · obtain ⟨ht,hl⟩ := h.supported _ a.property ha
    obtain ⟨hg,he,_⟩ := transform_spec a.property ht hl
    have hc := (transform_contAt a.property ht hl).comp (x:=a) continuous_subtype_val.continuousAt
    have hh := h.local_eq _ hg (he.symm ▸ ha) (form a.property ht hl)
    filter_upwards [hp,hc.eventually hh] with b hb hh
    simp only [color,hb,ite_eq_left ha]
    exact hh
  filter_upwards [hp] with b hb
  simp only [color,hb,ite_eq_right ha]

theorem Label.read (h : Label P tag) (hf : f ∈ U) (hp : P (profile f)) (hr : Form f) :
    color P tag f = tag f := by
  classical
  obtain ⟨s,hs,hg,hk⟩ := transform_rigid hf hr
  rw [color,ite_eq_left hp,h.scale_eq _ _ _ hs hg hk]

theorem Label.same (h : Label P tag) {a b : ↥U}
    (he : ConnectedComponents.mk a = ConnectedComponents.mk b) :
    color P tag a = color P tag b :=
  h.persists.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    (ConnectedComponents.coe_eq_coe'.1 he) mem_connectedComponent

theorem mark_branches (hf : f ∈ U) :
    ∃ b : Plane → Coeff → Plane, (∀ p ∈ marks f, Zeros.Branch f p (b p)) ∧
      ∀ᶠ g in 𝓝 f, BijOn (fun p => b p g) (marks f) (marks g) := by
  have hr := regular_of_mem hf
  have hs := simple_of_mem hf
  obtain ⟨b,hb,he⟩ := Zeros.exists_bijections hr hs
  refine ⟨b,fun p hp => hb p hp.1,?_⟩
  have hh : ∀ᶠ g in 𝓝 f, ∀ p ∈ zeros f, 0 < det g (b p g) ↔ 0 < det f p := by
    apply (Zeros.finite hr hs).eventually_all.mpr
    intro p hp
    have hc : ContinuousAt (fun g => det g (b p g)) f :=
      Zeros.det_continuous.continuousAt.comp (continuousAt_id.prodMk (hb p hp).continuous)
    have ht := hc.tendsto
    simp only [(hb p hp).start] at ht
    rcases lt_or_gt_of_ne (hs _ hp) with ha|ha
    · filter_upwards [ht.eventually (gt_mem_nhds ha)] with g hg
      exact iff_of_false hg.not_gt ha.not_gt
    filter_upwards [ht.eventually (lt_mem_nhds ha)] with g hg
    exact iff_of_true hg ha
  filter_upwards [he,hh] with g hg hh
  refine ⟨fun p hp => ⟨hg.1 hp.1,(hh _ hp.1).2 hp.2⟩,
    fun p hp q hq h => hg.2.1 hp.1 hq.1 h,?_⟩
  rintro q ⟨hq,ht⟩
  obtain ⟨p,hp,rfl⟩ := hg.2.2 hq
  exact ⟨p,⟨hp,(hh _ hp).1 ht⟩,rfl⟩

end Chambers.Chart
