import AscendDaleSwing261
import AscendMixedBefore261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles Confinement
open Bautin (model)
open Bautin.Sky (Flight)
open Bautin.Sky.Flight (future)
variable {p : Params} {m : Plane} {x : ℝ} {u : Flight p} {z : ℝ → Space}

theorem future_pos (hz : Trajectory (model p) z) (hp : future z⊆u.inside) : ∀ t, 0<(z t).2 :=
  hz.height_pos (hp (subset_closure ⟨0,by simp,rfl⟩)).1

theorem Dale.later (h : Dale p m) (hz : Trajectory (model p) z)
    (hp : future z⊆u.inside) (he : ∀ v∈future z, affine v≠m) :
    ∃ t, 0<t ∧ m.1<(affine (z t)).1 ∧ (affine (z t)).2=m.2 := by
  have hw := future_pos hz hp
  obtain ⟨a,b,hab,hb,ha,hh⟩ := h.swing hz hp he
  let y := fun t => m.2-(affine (z t)).2
  have hy (t : ℝ) : HasDerivAt y (-((z t).2*(vel (model p) (affine (z t))).2)) t := by
    have hv : HasDerivAt (fun t => (affine (z t)).2) ((z t).2*(vel (model p) (affine (z t))).2) t :=
      (hz.affine_rate (hw t).ne').snd
    exact hv.const_sub m.2
  by_contra! hn
  have hc := Excursion.upcross hab (fun t _ => (hy t).differentiableAt) (by
    intro t ht ht'
    have hneg := hb.trans_le ht.1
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

theorem Dale.after (h : Dale p m) (hz : Trajectory (model p) z) (hw : 0<(z 0).2)
    (hx : 0<x) (h₀ : affine (z 0)=launch m x) :
    ∃ d, 0<d ∧ ∀ t∈Ioo 0 d, m.2<(affine (z t)).2 := by
  have hv : HasDerivAt (fun t => (affine (z t)).2) ((z 0).2*(vel (model p) (affine (z 0))).2) 0 :=
    (hz.affine_rate hw.ne').snd
  let y := fun t => (affine (z t)).2-m.2
  have hpos : 0<deriv y 0 := by
    rw [(hv.sub_const _).deriv,h₀,←evalu,h.launch_rate]
    exact mul_pos hw (mul_pos hx h.upper)
  have he : y 0=0 := by simp [y,h₀,launch]
  have hh := eventually_nhdsWithin_sign_eq_of_deriv_pos hpos he
  have hr : ∀ᶠ t in 𝓝[>] (0:ℝ), m.2<(affine (z t)).2 := by
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hn
    exact sub_pos.mp (sign_eq_one_iff.mp (ht.trans (sign_pos (sub_pos.mpr hn))))
  exact mem_nhdsGT_iff_exists_Ioo_subset.mp hr

theorem Dale.successor (h : Dale p m) (hz : Trajectory (model p) z)
    (hp : future z⊆u.inside) (he : ∀ v∈future z, affine v≠m)
    (hx : 0<x) (h₀ : affine (z 0)=launch m x) :
    ∃ t y, 0<t ∧ 0<y ∧ affine (z t)=launch m y ∧
      p.field.FirstHit (markRay m) (launch m x) (launch m y) := by
  have hw := future_pos hz hp
  obtain ⟨a,ha,ha₁,ha₂⟩ := h.later hz hp he
  obtain ⟨b,hb,hb'⟩ := h.after hz (hw _) hx h₀
  have hc : Continuous (affine ∘ z) := continuous_iff_continuousAt.mpr fun t =>
    (hz.affine_rate (hw t).ne').continuousAt
  let S := Icc b a ∩ {t | m.1≤(affine (z t)).1 ∧ (affine (z t)).2=m.2}
  have hk : IsCompact S := isCompact_Icc.inter_right
    ((isClosed_le continuous_const hc.fst).inter (isClosed_eq hc.snd continuous_const))
  have hi : a∈S := ⟨⟨le_of_not_gt (fun e => (hb' _ ⟨ha,e⟩).ne' ha₂),le_rfl⟩,ha₁.le,ha₂⟩
  obtain ⟨t,ht,hm⟩ := hk.exists_isMinOn ⟨_,hi⟩ continuous_id.continuousOn
  have ht' := hb.trans_le ht.1.1
  have hpos := lt_of_le_of_ne ht.2.1 (fun e => he _ (subset_closure ⟨t,ht'.le,rfl⟩) (Prod.ext e.symm ht.2.2))
  have h₁ := (launch_at ht.2.2).symm
  have hh : ∀ s∈Ioo 0 t, affine (z s)∉markRay m := by
    rintro s hs ⟨r,hr,hv⟩
    have hy : (affine (z s)).2=m.2 := by rw [←hv];simp [launch]
    have hs' : b≤s := le_of_not_gt (fun e => (hb' _ ⟨hs.1,e⟩).ne' hy)
    have hc : m.1≤(affine (z s)).1 := by rw [←hv];exact le_add_of_nonneg_right hr.le
    exact hs.2.not_ge (hm ⟨⟨hs',hs.2.le.trans ht.1.2⟩,hc,hy⟩)
  have hr := clock_hit hz hw ht' hh
  rw [h₀,h₁,model_field] at hr
  exact ⟨t,_,ht',sub_pos.mpr hpos,h₁,hr⟩

end Chambers.Ascend
