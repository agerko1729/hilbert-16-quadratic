import FourCycles.CycleIsolation
import FourCycles.PhysicalRetention

/-! Uniform isolation near a hyperbolic cycle. Both the initial point
and the coefficients may vary. This extends the proofs of
`crossing_open` and `Section.point_isolated` in FourCycles.ChartIsolation
and FourCycles.CycleIsolation to a moving return germ. -/
open Function Set Filter FourCycles FourCycles.Retention
open scoped Topology
noncomputable section
namespace Chambers.Capture

variable {B : Chart} {a b : ℝ} {F : FourCycles.Field} {Γ : Orbit}

theorem joint_cross {c : Flow.Coeff} {T : ℝ} {z : ℝ → Plane} (hT : 0 < T)
    (hz : ∀ t ∈ Icc 0 T, HasDerivAt z ((Flow.field c).eval (z t)) t)
    (he : z T = B.point 0) (hr : (0:ℝ) ∈ Ioo a b)
    (hn : wedge ((Flow.field c).eval (B.point 0)) B.dir ≠ 0) :
    ∀ᶠ x in 𝓝 (c,z 0), ∀ Λ : Orbit, (Flow.field x.1).PeriodicOrbit Λ → x.2 ∈ Λ →
      (Λ ∩ B.point '' Ioo a b).Nonempty := by
  let p : Flow.Data := (c,z 0)
  obtain ⟨ψ,V,hV,δ,hδ,heq,hd⟩ := Flow.analytic_along c hT.le hz
  have ht : T ∈ Ioo 0 (T+δ) := ⟨hT,lt_add_of_pos_right _ hδ⟩
  obtain ⟨ha,hs⟩ := (hd p (mem_of_mem_nhds hV)).2 T ⟨by linarith,ht.2⟩
  have hx : ψ (p,T) = B.point 0 := (heq _ ⟨hT.le,le_rfl⟩).trans he
  let f := B.height ∘ ψ
  have hf : ContDiffAt ℝ 1 f (p,T) :=
    (B.smooth_height.of_le le_top).contDiffAt.comp _ ha.contDiffAt
  have hv : fderiv ℝ f (p,T) (0,1) ≠ 0 := by
    have h := (hf.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt T
      ((hasDerivAt_const T p).prodMk (hasDerivAt_id T))
    rw [h.unique (B.heightD hs),hx]
    exact hn
  have hi : ((fderiv ℝ f (p,T)).comp (ContinuousLinearMap.inr ℝ Flow.Data ℝ)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hv),?_⟩
    ext
    simp
  let τ := hf.implicitFunction one_ne_zero hi
  have hτ : τ p = T := hf.implicitFunction_apply_self one_ne_zero hi
  have cτ : ContinuousAt τ p := (hf.contDiffAt_implicitFunction one_ne_zero hi).continuousAt
  have hc : ContinuousAt (fun x => B.coord (ψ (x,τ x))) p :=
    B.smooth_coord.continuous.continuousAt.comp (ha.continuousAt.comp_of_eq
      (continuousAt_id.prodMk cτ) (by simp [hτ]))
  have hb : B.coord (ψ (p,τ p)) ∈ Ioo a b := by rwa [hτ,hx,B.coord_point]
  filter_upwards [hV,hf.eventually_apply_implicitFunction one_ne_zero hi,
    cτ.preimage_mem_nhds (isOpen_Ioo.mem_nhds (show τ p ∈ Ioo 0 (T+δ) by rwa [hτ])),
    hc.preimage_mem_nhds (isOpen_Ioo.mem_nhds hb)] with x hxu hfe htime hc Λ hΛ hx'
  obtain ⟨v,hv,_,_,rfl⟩ := hΛ
  obtain ⟨s,hxs⟩ := hx'
  change 0 < τ x ∧ τ x < T+δ at htime
  have has (u : ℝ) (hu : u ∈ Icc 0 (τ x)) :
      HasDerivAt (fun t => ψ (x,t)) ((Flow.field x.1).eval (ψ (x,u))) u :=
    ((hd x hxu).2 u ⟨by linarith [hu.1],hu.2.trans_lt htime.2⟩).2
  have hh := Field.segment_unique has (fun t _ => hv.shift s t) (by simp [(hd x hxu).1,hxs])
  have hy : B.height (ψ (x,τ x)) = 0 := by
    change B.height (ψ (x,τ x)) = B.height (ψ (p,T)) at hfe
    rw [hx,B.height_point] at hfe
    exact hfe
  exact ⟨ψ (x,τ x),⟨τ x+s,(hh ⟨htime.1.le,le_rfl⟩).symm⟩,_,hc,B.point_coord hy⟩

theorem hit_section (S : Section F Γ) (hΓ : F.PeriodicOrbit Γ) (hr : (0:ℝ) ∈ Ioo a b) :
    ∃ W : Set Plane, IsOpen W ∧ Γ ⊆ W ∧ ∀ᶠ c in 𝓝 (Flow.coefficients F),
      ∀ Λ, (Flow.field c).PeriodicOrbit Λ → (Λ ∩ W).Nonempty →
        (Λ ∩ S.B.point '' Ioo a b).Nonempty := by
  let V : Set Flow.Data := {x | ∀ Λ, (Flow.field x.1).PeriodicOrbit Λ → x.2 ∈ Λ →
    (Λ ∩ S.B.point '' Ioo a b).Nonempty}
  have ht : wedge (F.eval (S.B.point 0)) S.B.dir ≠ 0 := by
    rw [S.B.point_zero,←S.vel,S.B.normal]
    exact S.B.norm_pos.ne'
  have hx : S.B.point 0 ∈ Γ := S.B.point_zero.symm ▸ S.pt_mem
  have hsub : {Flow.coefficients F} ×ˢ Γ ⊆ interior V := by
    rintro ⟨c,y⟩ ⟨hc,hy⟩
    have hce : c = Flow.coefficients F := hc
    subst c
    obtain ⟨z,hz,_,⟨T,hT,hp⟩,he⟩ := hΓ
    change y ∈ Γ at hy
    rw [←he] at hy
    have hx : S.B.point 0 ∈ range z := he.symm.subset hx
    obtain ⟨s,rfl⟩ := hy
    rw [←hp.image_Ioc hT s] at hx
    obtain ⟨t,ht',hy⟩ := hx
    have hpt : z (t-s+s) = S.B.point 0 := by simpa using hy
    have hc := joint_cross (c := Flow.coefficients F) (sub_pos.mpr ht'.1)
      (fun x _ => hz.shift s x) hpt hr ht
    rw [mem_interior_iff_mem_nhds]
    simpa only [zero_add] using! hc
  obtain ⟨A,W,hA,hW,hc,hw,hs⟩ :=
    generalized_tube_lemma isCompact_singleton (Rotation.compact_orbit hΓ) isOpen_interior hsub
  refine ⟨W,hW,hw,?_⟩
  filter_upwards [hA.mem_nhds (hc (mem_singleton _))] with c hca Λ hp hn
  obtain ⟨x,hx,hx'⟩ := hn
  exact (interior_subset (hs (show (c,x) ∈ A ×ˢ W from ⟨hca,hx'⟩))) Λ hp hx

/-- A periodic intersection closest to a fixed point must itself be
fixed, because the return is strictly increasing and invertible on
each side of that point within its image. -/
theorem closest {C : Set ℝ} {P : ℝ → ℝ} {r : ℝ} (hc : IsClosed C)
    (hr : r ∈ Icc a b) (hne : (Icc a b ∩ C).Nonempty)
    (hP : ContinuousOn P (Icc a b)) (hm : StrictMonoOn P (Icc a b))
    (he : P r = r) (hu : ∀ x ∈ Icc a b, P x = x → x = r)
    (hi : ∀ x ∈ Icc a b, x ∈ C ↔ P x ∈ C) : r ∈ C := by
  obtain ⟨x,⟨hx,hx'⟩,hmin⟩ := (isCompact_Icc.inter_right hc).exists_isMinOn hne
    (show ContinuousOn (fun y => |y-r|) (Icc a b ∩ C) by fun_prop)
  have hv := (hi x hx).mp hx'
  have e : P x = x := by
    rcases lt_trichotomy x r with hn|rfl|hp
    · have hn' : P x < r := (hm hx hr hn).trans_eq he
      apply le_antisymm
      · by_contra! h
        have ht : |x-r| ≤ |P x-r| := hmin ⟨⟨hx.1.trans h.le,hn'.le.trans hr.2⟩,hv⟩
        rw [abs_of_neg (sub_neg.mpr hn),abs_of_neg (sub_neg.mpr hn')] at ht
        linarith
      by_contra! h
      have hs : Icc x r ⊆ Icc a b := Icc_subset_Icc hx.1 hr.2
      obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc hn.le (hP.mono hs)
        (show x ∈ Icc (P x) (P r) by rw [he]; exact ⟨h.le,hn.le⟩)
      have hcy := (hi y (hs hy)).mpr (hy'.symm ▸ hx')
      have ht : |x-r| ≤ |y-r| := hmin ⟨hs hy,hcy⟩
      rw [abs_of_neg (sub_neg.mpr hn),abs_of_nonpos (sub_nonpos.mpr hy.2)] at ht
      have : y = x := by linarith [hy.1]
      subst y
      exact h.ne hy'
    · exact he
    have hp' : r < P x := he.symm.trans_lt (hm hr hx hp)
    apply le_antisymm
    · by_contra! h
      have hs : Icc r x ⊆ Icc a b := Icc_subset_Icc hr.1 hx.2
      obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc hp.le (hP.mono hs)
        (show x ∈ Icc (P r) (P x) by rw [he]; exact ⟨hp.le,h.le⟩)
      have hcy := (hi y (hs hy)).mpr (hy'.symm ▸ hx')
      have ht : |x-r| ≤ |y-r| := hmin ⟨hs hy,hcy⟩
      rw [abs_of_pos (sub_pos.mpr hp),abs_of_nonneg (sub_nonneg.mpr hy.1)] at ht
      have : y = x := by linarith [hy.2]
      subst y
      exact h.ne' hy'
    by_contra! h
    have ht : |x-r| ≤ |P x-r| := hmin ⟨⟨hr.1.trans hp'.le,h.le.trans hx.2⟩,hv⟩
    rw [abs_of_pos (sub_pos.mpr hp),abs_of_pos (sub_pos.mpr hp')] at ht
    linarith
  exact hu x hx e ▸ hx'

private theorem control (S : Section F Γ) (hΓ : F.hyperbolic Γ) :
    ∃ z : Flow.Coeff → ℝ, z (Flow.coefficients F) = 0 ∧ ContinuousAt z (Flow.coefficients F) ∧
      ∀ᶠ v in 𝓝 (Section.origin F), 0 < deriv (S.P v.1) v.2 ∧
        (S.P v.1 v.2 = v.2 ↔ v.2 = z v.1) ∧
        (Flow.field v.1).FirstHit (S.B.sectionSet S.d) (S.B.point v.2) (S.B.point (S.P v.1 v.2)) := by
  let c := Flow.coefficients F
  have hd : ContDiffAt ℝ 1 S.disp (c,0) := S.analytic_disp.contDiffAt
  have h₁ := (hd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_const (0:ℝ) c).prodMk (hasDerivAt_id (0:ℝ)))
  have hh : fderiv ℝ S.disp (c,0) (0,1) ≠ 0 := h₁.deriv.symm.trans_ne (S.disp_simple hΓ)
  have hi : ((fderiv ℝ S.disp (c,0)).comp
      (ContinuousLinearMap.inr ℝ Flow.Coeff ℝ)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hh),?_⟩
    ext
    simp
  let z := hd.implicitFunction one_ne_zero hi
  refine ⟨z,hd.implicitFunction_apply_self one_ne_zero hi,
    (hd.contDiffAt_implicitFunction one_ne_zero hi).continuousAt,?_⟩
  obtain ⟨P,r,hP,_⟩ := hΓ
  have ha : ContDiffAt ℝ 1 S.ret (c,0) := S.analytic_ret.contDiffAt
  have hk := S.positive hP.periodic
  rw [S.deriv_P (ha.differentiableAt one_ne_zero)] at hk
  have hC : ContinuousAt (fun v => fderiv ℝ S.ret v (0,1)) (c,0) :=
    (ha.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  filter_upwards [hC.eventually_const_lt hk,ha.eventually (by simp),S.near_first,
    hd.eventually_apply_eq_iff_implicitFunction one_ne_zero hi] with v hk hA hF he
  have hd' : 0 < deriv (S.P v.1) v.2 := by
    rw [S.deriv_P (hA.differentiableAt one_ne_zero)]
    exact hk
  refine ⟨hd',?_,hF.2.2⟩
  change S.disp v = S.disp (Section.origin F) ↔ z v.1 = v.2 at he
  rw [S.disp_origin] at he
  exact sub_eq_zero.symm.trans (he.trans eq_comm)

/-- Every sufficiently close periodic point belongs to the unique
continuation of the original orbit. The whole continued orbit stays
in an arbitrarily prescribed open neighborhood. -/
theorem uniform (hΓ : F.hyperbolic Γ) (hp : F.PeriodicOrbit Γ)
    {V : Set Plane} (hv : IsOpen V) (hV : Γ ⊆ V) :
    ∃ W : Set Plane, IsOpen W ∧ Γ ⊆ W ∧ ∀ᶠ c in 𝓝 (Flow.coefficients F),
      ∃ Λ ∈ (Flow.field c).cycles, (Flow.field c).hyperbolic Λ ∧ Λ ⊆ V ∧
        ∀ G, (Flow.field c).PeriodicOrbit G → (G ∩ W).Nonempty → G = Λ := by
  obtain ⟨S⟩ := section_exists hp
  obtain ⟨z,_,_,hh⟩ := control S hΓ
  obtain ⟨A,hA,K,hK,h⟩ := mem_nhds_prod_iff.1 (hh.and (S.near_cycle hv hV (S.positive hp)))
  obtain ⟨l,u,hl,hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hK
  obtain ⟨a,ha,ha'⟩ := exists_between hl.1
  obtain ⟨b,hb',hb⟩ := exists_between hl.2
  have h₀ : (0:ℝ) ∈ Ioo a b := ⟨ha',hb'⟩
  obtain ⟨W,hW,hsub,hw⟩ := hit_section S hp h₀
  refine ⟨W,hW,hsub,?_⟩
  filter_upwards [hA,hw,S.simple_persists hΓ (isOpen_Ioo.mem_nhds h₀)] with c hca hw hr
  have H (x : ℝ) (hx : x ∈ Icc a b) :=
    h (show (c,x) ∈ A ×ˢ K from ⟨hca,hu ⟨ha.trans_le hx.1,hx.2.trans_lt hb⟩⟩)
  obtain ⟨x,hx,hroot,hd⟩ := hr
  have hs := Ioo_subset_Icc_self hx
  have hfix : S.P c x = x := sub_eq_zero.mp hroot
  have he : x = z c := (H x hs).1.2.1.1 hfix
  subst x
  obtain ⟨Λ,hΛ,hhΛ,hv',hsec⟩ := (H _ hs).2 hroot hd
  have hm : S.B.point (z c) ∈ Λ :=
    (show S.B.point (z c) ∈ Λ ∩ S.B.sectionSet S.d by rw [hsec]; exact mem_singleton _).1
  have hC : ContinuousOn (S.P c) (Icc a b) := fun x hx =>
    (differentiableAt_of_deriv_ne_zero (H x hx).1.1.ne').continuousAt.continuousWithinAt
  have hM := strictMonoOn_of_deriv_pos (convex_Icc a b) hC
    (fun x hx => (H x (interior_subset hx)).1.1)
  refine ⟨Λ,hΛ,hhΛ,hv',?_⟩
  intro G hG hi
  obtain ⟨_,hx,y,hy,rfl⟩ := hw G hG hi
  have hc : IsClosed (S.B.point ⁻¹' G) :=
    (Rotation.compact_orbit hG).isClosed.preimage S.B.smooth_point.continuous
  have he := closest hc hs ⟨y,Ioo_subset_Icc_self hy,hx⟩ hC hM hfix
    (fun x hx => (H x hx).1.2.1.1) (fun x hx => (H x hx).1.2.2.mem_iff hG)
  exact hG.eq_of_mem hΛ.1 he hm

end Chambers.Capture
