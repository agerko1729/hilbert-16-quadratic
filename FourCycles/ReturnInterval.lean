module

public import FourCycles.ChartIsolation
public import FourCycles.RayFamily

@[expose] public section

/-!
# Persistence from a strict return interval

A transverse first return taking a closed interval of the positive ray into
its interior gives a limit cycle for all nearby quadratic fields. Only the
reference field has to vanish at the base of the ray. No simple zero is required.
The conclusion records the unique intersection with the ray, so disjoint
intervals can be used to count distinct cycles.
-/

namespace FourCycles.Rotation
open Set Filter Confinement
open scoped Topology ContDiff
noncomputable section

private def axis (m : Plane) : Retention.Chart := ⟨m,(0,-1),by simp⟩

private theorem axis_point (m : Plane) (x : ℝ) : (axis m).point x = launch m x := by
  simp [axis, launch, Retention.Chart.point, Retention.Chart.dir, Prod.smul_mk]

/-- Once a strict return interval is given, isolation only needs the
section, not a trapping region for the perturbed field. -/
theorem cycle_of_return_interval {F : Field} {m : Plane} {l h : ℝ} (hl : 0 < l) (hlh : l < h)
    {f : ℝ → ℝ} (hf : MapsTo f (Icc l h) (Ioo l h))
    (hret : ∀ r ∈ Icc l h, F.FirstHit (markRay m) (launch m r) (launch m (f r)))
    (hn : ∀ r ∈ Icc l h, (F.eval (launch m r)).2 ≠ 0)
    (hc : ContinuousOn f (Icc l h)) (ha : AnalyticOnNhd ℝ f (Ioo l h)) :
    ∃ Γ ∈ F.cycles, ∃ x ∈ Ioo l h, Γ ∩ markRay m = {launch m x} := by
  obtain ⟨x,hx,hfix,hiso⟩ := isolated_fixed hlh hf hc ha
  have hx' := Ioo_subset_Icc_self hx
  have hr := hret x hx'
  rw [hfix] at hr
  obtain ⟨Γ,hΓ,hcross⟩ := hr.periodic ⟨x,hl.trans hx.1,rfl⟩
  have hpt : launch m x ∈ Γ :=
    (show launch m x ∈ Γ ∩ markRay m by rw [hcross]; exact mem_singleton _).1
  have htr : wedge (F.eval ((axis m).point x)) (axis m).dir ≠ 0 := by
    rw [axis_point]
    simpa [wedge,axis,Retention.Chart.dir] using hn x hx'
  obtain ⟨U,ho,hu,hmeet⟩ := Retention.crossing_open hΓ
    (show (axis m).point x ∈ Γ by rwa [axis_point]) hx htr
  obtain ⟨V,hV,hopen,hxV⟩ := mem_nhds_iff.mp hiso
  let bad := launch m '' (Icc l h \ V)
  have hbad : IsClosed bad := ((isCompact_Icc.diff hopen).image
    (launch_analytic m).continuous).isClosed
  refine ⟨Γ,⟨hΓ,U ∩ badᶜ,ho.inter hbad.isOpen_compl,?_,?_⟩,x,hx,hcross⟩
  · intro z hz
    refine ⟨hu hz,?_⟩
    rintro ⟨y,⟨hy,hyV⟩,rfl⟩
    have he : launch m y ∈ Γ ∩ markRay m := ⟨hz,y,hl.trans_le hy.1,rfl⟩
    rw [hcross,mem_singleton_iff] at he
    have hyx : y = x := launch_injective m he
    exact hyV (hyx.symm ▸ hxV)
  · intro Γ' hp hsub
    have hm : (Γ' ∩ U).Nonempty := by
      obtain ⟨z,hz⟩ : Γ'.Nonempty := by
        obtain ⟨z,_,_,_,rfl⟩ := hp
        exact ⟨z 0,mem_range_self 0⟩
      exact ⟨z,hz,(hsub hz).1⟩
    obtain ⟨_,hy,y,hy',rfl⟩ := hmeet Γ' hp hm
    rw [axis_point] at hy
    let C := Icc l h ∩ {t : ℝ | launch m t ∈ Γ'}
    have hcomp : IsCompact C := isCompact_Icc.inter_right
      ((compact_orbit hp).isClosed.preimage (launch_analytic m).continuous)
    have hne : C.Nonempty := ⟨y,Ioo_subset_Icc_self hy',hy⟩
    have hmaps : MapsTo f (Icc l h) (Icc l h) := fun _ ht => Ioo_subset_Icc_self (hf ht)
    have hC : MapsTo f C C := fun _ ht =>
      ⟨hmaps ht.1,(hret _ ht.1).mem_orbit hp ht.2⟩
    have hi : InjOn f (Icc l h) := by
      intro a ha' b hb' he
      have ht := hret a ha'
      rw [he] at ht
      exact launch_injective m (ht.injective (hret b hb')
        ⟨a,hl.trans_le ha'.1,rfl⟩ ⟨b,hl.trans_le hb'.1,rfl⟩)
    have hmon := monotone_square hlh.le hmaps hc hi
    obtain ⟨t,ht,hft⟩ := compact_fixed hcomp hne (hC.comp hC)
      ((hc.comp hc hmaps).mono inter_subset_left) (hmon.mono inter_subset_left)
    have htV : t ∈ V := by
      by_contra h
      exact (hsub ht.2).2 ⟨t,⟨ht.1,h⟩,rfl⟩
    have he := hV htV hft
    exact hp.eq_of_mem hΓ ht.2 (he.symm ▸ hpt)

/-- Strict return intervals persist in all twelve coefficients and in
the position of the ray. Only the reference center is an equilibrium. -/
theorem persistent_return_interval {F : Field} {m : Plane} {l h : ℝ}
    (hl : 0 < l) (hlh : l < h) (he : F.eval m = 0)
    (hr : ∀ x ∈ Icc l h, HasRay F m x)
    (hf : MapsTo (rayReturn F m) (Icc l h) (Ioo l h)) :
    ∀ᶠ d in 𝓝 (Flow.coefficients F,m),
      ∃ Γ ∈ (Flow.field d.1).cycles, ∃ x ∈ Ioo l h, Γ ∩ markRay d.2 = {launch d.2 x} := by
  let f := fun p : Flow.Data × ℝ => rayDisp p + p.2
  have eq (d : Flow.Data) (x : ℝ) : f (d,x) = rayReturn (Flow.field d.1) d.2 x :=
    sub_add_cancel _ _
  have hall : ∀ᶠ d in 𝓝 (Flow.coefficients F,m), ∀ x ∈ Icc l h,
      HasRay (Flow.field d.1) d.2 x ∧ rayReturn (Flow.field d.1) d.2 x ∈ Ioo l h ∧
        AnalyticAt ℝ f (d,x) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x hx
    obtain ⟨ha,hh⟩ := (hr x hx).family he
    have H : AnalyticAt ℝ f ((Flow.coefficients F,m),x) := ha.add analyticAt_snd
    have hv : f ((Flow.coefficients F,m),x) ∈ Ioo l h := by rw [eq]; exact hf hx
    filter_upwards [hh,H.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hv),
      H.eventually_analyticAt] with p hp hmem hp'
    exact ⟨hp,(eq p.1 p.2) ▸ hmem,hp'⟩
  filter_upwards [hall] with d hd
  have ha (x : ℝ) (hx : x ∈ Icc l h) : AnalyticAt ℝ (rayReturn (Flow.field d.1) d.2) x := by
    rw [← funext (eq d)]
    exact (hd x hx).2.2.comp (analyticAt_const.prod analyticAt_id)
  exact cycle_of_return_interval hl hlh (fun _ hx => (hd _ hx).2.1)
    (fun _ hx => (hd _ hx).1.hit) (fun _ hx => (hd _ hx).1.start)
    (fun x hx => (ha x hx).continuousAt.continuousWithinAt)
    (fun x hx => ha x (Ioo_subset_Icc_self hx))

/-- Strict trapping is only needed at the reference coefficients, in
coordinates centered at the reference equilibrium. -/
theorem persistent_cycle_of_section {F G : Field} {m : Plane} (he : F.about m = G)
    {K : Set Plane} (hK : IsCompact K) (ht : Turns G K) (hin : Inward G K)
    (h0 : G.eval 0 = 0) {l h : ℝ} (hl : 0 < l) (hlh : l < h)
    (hsec : ∀ z ∈ K, z ∈ ray → z.1 ∈ Icc l h) (hk : ∀ r ∈ Icc l h, (r,0) ∈ K) :
    ∀ᶠ c in 𝓝 (Flow.coefficients F),
      ∃ Γ ∈ (Flow.field c).cycles, ∃ x ∈ Ioo l h, Γ ∩ markRay m = {launch m x} := by
  subst G
  have hn (x : ℝ) (hx : x ∈ Icc l h) : (F.eval (launch m x)).2 ≠ 0 := by
    simpa only [Field.eval_about,launch] using ht.transverse (hk _ hx) ⟨hl.trans_le hx.1,rfl⟩
  have H (x : ℝ) (hx : x ∈ Icc l h) : HasRay F m x ∧ rayReturn F m x ∈ Ioo l h := by
    obtain ⟨v,⟨_,hv⟩,hr⟩ := ht.first_hit hK hin.traps (hk x hx) ⟨hl.trans_le hx.1,rfl⟩
    have ho : v ∈ interior K := by
      obtain ⟨T,hT,z,hz,hz',hd,_⟩ := hr
      rw [← hz']
      exact hin hd (hz.symm ▸ hk x hx) T ⟨hT,le_rfl⟩
    have hve : (v.1,0) = v := Prod.ext rfl hv.2.symm
    have hy : v.1 ∈ Ioo l h := by
      rw [← interior_Icc,mem_interior_iff_mem_nhds]
      have hmem : ∀ᶠ y : ℝ in 𝓝 v.1, (y,0) ∈ interior K :=
        (continuousAt_id.prodMk continuousAt_const).eventually_mem
          (isOpen_interior.mem_nhds (show (v.1,0) ∈ interior K by rwa [hve]))
      filter_upwards [hmem,Ioi_mem_nhds hv.1] with y hy hp
      exact hsec (y,0) (interior_subset hy) ⟨hp,rfl⟩
    have hh : F.FirstHit (markRay m) (launch m x) (launch m v.1) :=
      Field.about_hit (by rwa [hve])
    have eq := rayReturn_eq hv.1 hh
    refine ⟨⟨hl.trans_le hx.1,eq.symm ▸ hv.1,hn _ hx,?_,?_⟩,eq.symm ▸ hy⟩
    · rw [eq]; exact hn _ (Ioo_subset_Icc_self hy)
    · rwa [eq]
  have hh := persistent_return_interval hl hlh (show F.eval m = 0 by simpa using h0)
    (fun x hx => (H x hx).1) (fun x hx => (H x hx).2)
  exact (continuousAt_id.prodMk continuousAt_const).eventually hh

end
end FourCycles.Rotation
