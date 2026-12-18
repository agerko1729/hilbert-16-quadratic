import AscendMixedSwing261

/-! Actual first backward intersections with the marked ray
on a compactified trajectory. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles Confinement
open Bautin (model)
open Bautin.Sky (Flight)
open Bautin.Sky.Flight (past)
variable {p : Params} {m : Plane} {x : ℝ} {u : Flight p} {z : ℝ → Space}

theorem launch_at {a : Plane} (h : a.2=m.2) : launch m (a.1-m.1)=a :=
  Prod.ext (by simp [launch]) (by simpa [launch] using h.symm)

theorem past_pos (hz : Trajectory (model p) z) (hp : past z⊆u.inside) : ∀ t, 0<(z t).2 :=
  hz.height_pos (hp (subset_closure ⟨0,by simp,rfl⟩)).1

theorem Well.previous (h : Well p m) (hz : Trajectory (model p) z)
    (hp : past z⊆u.inside) (he : ∀ v∈past z, affine v≠m) :
    ∃ t, t<0 ∧ m.1<(affine (z t)).1 ∧ (affine (z t)).2=m.2 := by
  have hw := past_pos hz hp
  obtain ⟨a,b,hab,hb,ha,hh⟩ := h.swing hz hp he
  let y := fun t => m.2-(affine (z t)).2
  have hy (t : ℝ) : HasDerivAt y (-((z t).2*(vel (model p) (affine (z t))).2)) t := by
    have hv : HasDerivAt (fun t => (affine (z t)).2) ((z t).2*(vel (model p) (affine (z t))).2) t :=
      (hz.affine_rate (hw t).ne').snd
    exact hv.const_sub m.2
  by_contra! hn
  have hc := Excursion.upcross hab (fun t _ => (hy t).differentiableAt) (by
    intro t ht ht'
    have hneg := ht.2.trans_lt hb
    have heq := (sub_eq_zero.mp ht').symm
    have hx : (affine (z t)).1<m.1 := by
      apply lt_of_le_of_ne
      · exact le_of_not_gt (fun hh => hn t hneg hh heq)
      intro h₁
      exact he _ (subset_closure ⟨t,hneg.le,rfl⟩) (Prod.ext h₁ heq)
    rw [(hy t).deriv,←evalu,←launch_at heq,h.launch_rate]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (hw t) (mul_neg_of_neg_of_pos (sub_neg.mpr hx) h.upper)))
    (sub_nonneg.mpr ha.le)
  exact (sub_neg.mpr hh).not_ge hc.le

theorem Well.before (h : Well p m) (hz : Trajectory (model p) z) (hw : 0<(z 0).2)
    (hx : 0<x) (h₀ : affine (z 0)=launch m x) :
    ∃ d, d<0 ∧ ∀ t∈Ioo d 0, (affine (z t)).2<m.2 := by
  have hv : HasDerivAt (fun t => (affine (z t)).2) ((z 0).2*(vel (model p) (affine (z 0))).2) 0 :=
    (hz.affine_rate hw.ne').snd
  let y := fun t => (affine (z t)).2-m.2
  have hpos : 0<deriv y 0 := by
    rw [(hv.sub_const _).deriv,h₀,←evalu,h.launch_rate]
    exact mul_pos hw (mul_pos hx h.upper)
  have he : y 0=0 := by simp [y,h₀,launch]
  have hh := eventually_nhdsWithin_sign_eq_of_deriv_pos hpos he
  have hr : ∀ᶠ t in 𝓝[<] (0:ℝ), (affine (z t)).2<m.2 := by
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hn
    exact sub_neg.mp (sign_eq_neg_one_iff.mp (ht.trans (sign_neg (sub_neg.mpr hn))))
  exact mem_nhdsLT_iff_exists_Ioo_subset.mp hr

theorem Well.predecessor (h : Well p m) (hz : Trajectory (model p) z)
    (hp : past z⊆u.inside) (he : ∀ v∈past z, affine v≠m)
    (hx : 0<x) (h₀ : affine (z 0)=launch m x) :
    ∃ t y, t<0 ∧ 0<y ∧ affine (z t)=launch m y ∧
      p.field.FirstHit (markRay m) (launch m y) (launch m x) := by
  have hw := past_pos hz hp
  obtain ⟨a,ha,ha₁,ha₂⟩ := h.previous hz hp he
  obtain ⟨b,hb,hb'⟩ := h.before hz (hw _) hx h₀
  have hc : Continuous (affine ∘ z) := continuous_iff_continuousAt.mpr fun t =>
    (hz.affine_rate (hw t).ne').continuousAt
  let S := Icc a b ∩ {t | m.1≤(affine (z t)).1 ∧ (affine (z t)).2=m.2}
  have hk : IsCompact S := isCompact_Icc.inter_right
    ((isClosed_le continuous_const hc.fst).inter (isClosed_eq hc.snd continuous_const))
  have hi : a∈S := ⟨⟨le_rfl,le_of_not_gt (fun e => (hb' _ ⟨e,ha⟩).ne ha₂)⟩,ha₁.le,ha₂⟩
  obtain ⟨t,ht,hm⟩ := hk.exists_isMaxOn ⟨_,hi⟩ continuous_id.continuousOn
  have hneg := ht.1.2.trans_lt hb
  have hpos := lt_of_le_of_ne ht.2.1 (fun e => he _ (subset_closure ⟨t,hneg.le,rfl⟩) (Prod.ext e.symm ht.2.2))
  have h₁ := (launch_at ht.2.2).symm
  have hh : ∀ s∈Ioo t 0, affine (z s)∉markRay m := by
    rintro s hs ⟨r,hr,hv⟩
    have hy : (affine (z s)).2=m.2 := by rw [←hv];simp [launch]
    have hs' : s≤b := le_of_not_gt (fun e => (hb' _ ⟨e,hs.2⟩).ne hy)
    have hc : m.1≤(affine (z s)).1 := by rw [←hv];exact le_add_of_nonneg_right hr.le
    exact hs.1.not_ge (hm ⟨⟨ht.1.1.trans hs.1.le,hs'⟩,hc,hy⟩)
  have hr := clock_hit hz hw hneg hh
  rw [h₁,h₀,model_field] at hr
  exact ⟨t,_,hneg,sub_pos.mpr hpos,h₁,hr⟩

end Chambers.Ascend
