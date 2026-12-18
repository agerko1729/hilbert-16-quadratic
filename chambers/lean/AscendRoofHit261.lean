import AscendRoofSwing261

/-! Every positive launch through the source up to
the strict comparison graph has an ascending return. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles Confinement
open Bautin (model)
open Bautin.Sky (Roof)
variable {p : Params} {m : Plane} {z : ℝ → Space} {x : ℝ}

theorem Well.after_hit (h : Well p m) (hz : Trajectory (model p) z) (hw : 0<(z 0).2)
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

namespace Well
variable (h : Well p m)
def roof (_h : Well p m) (u : Roof p) := u.path m.2-m.1
theorem roof_at (u : Roof p) (x : ℝ) : launch m x∈u.sector ↔ x<h.roof u := by
  change 0<(launch m x).2 ∧ 0<u.span (launch m x) ↔ _
  have he : (launch m x).2=m.2 := by simp [launch]
  rw [u.span_eq _ (he.symm ▸ h.upper),he,mul_pos_iff_of_pos_right h.upper]
  simp only [h.upper,true_and,roof]
  change 0<u.path m.2-(m.1+x) ↔ _
  constructor <;> intro hh <;> linarith only [hh]


theorem roof_stay (hz : Trajectory (model p) z) (hw : 0<(z 0).2)
    (u : Roof p) (hx : x≤h.roof u) (h₀ : affine (z 0)=launch m x) :
    ∀ t, 0<t → z t∈u.inside := by
  intro t ht
  rcases hx.lt_or_eq with e|e
  · exact u.remains hz ⟨hw,h₀.symm ▸ (h.roof_at u _).mpr e⟩ ht.le
  have hy : 0<(affine (z 0)).2 := by rw [h₀];simpa [launch] using h.upper
  have he : u.span (affine (z 0))=0 := by
    rw [u.span_eq _ hy,h₀,e]
    simp [launch,roof]
  have hd := u.span_rate hz 0 hw hy
  have hu := eventually_nhdsWithin_sign_eq_of_deriv_pos
    (show 0<deriv (fun t => u.span (affine (z t))) 0 by
      rw [hd.deriv,he,mul_zero,zero_sub]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos hw hy) (u.neg hy))) he
  have hh := (hz.affine_rate hw.ne').continuousAt.snd.eventually_mem (Ioi_mem_nhds hy)
  obtain ⟨a,ha,hh,hu⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), r∈Ioo 0 t from Ioo_mem_nhdsGT ht).and
    ((hh.and hu).filter_mono nhdsWithin_le_nhds)).exists
  exact u.remains hz ⟨hz.height_pos hw a,hh,sign_eq_one_iff.mp (hu.trans (sign_pos (sub_pos.mpr ha.1)))⟩ ha.2.le

theorem roof_hit (ht : 0<p.field.trace m) (u : Roof p)
    (hf : (Limit.fixed (model p)).Finite) (hx : x∈Ioc 0 (h.roof u)) :
    ∃ z : ℝ → Space, ∃ t, Trajectory (model p) z ∧ 0<(z 0).2 ∧ 0<t ∧
      affine (z 0)=launch m x ∧ affine (z t)=launch m (rayReturn p.field m x) ∧
      HasRay p.field m x ∧ rayReturn p.field m x<h.roof u := by
  obtain ⟨z,hz₀,hz⟩ := Solution.complete (model p) (Lift.up_disk (launch m x))
  have h₀ : affine (z 0)=launch m x := by rw [hz₀,Lift.affine_up]
  have hw : 0<(z 0).2 := by rw [hz₀];exact Wheel.up_pos _
  have hv : compact (model p) (z 0)≠0 := by
    intro he
    have hh := congrArg Prod.snd (finite_zero hw.ne' he).2
    rw [h₀,←evalu,h.launch_rate] at hh
    exact (mul_pos hx.1 h.upper).ne' hh
  have hz := hz.trajectory hv
  have hs := h.roof_stay hz hw u hx.2 h₀
  have hW := hz.height_pos hw
  obtain ⟨a,ha,ha'⟩ := h.after_hit hz hw hx.1 h₀
  obtain ⟨b,hb,hb₁,hb₂⟩ := h.later ht u hf hz hw ((eventually_gt_atTop 0).mono hs) a
  have hc : Continuous (affine ∘ z) := continuous_iff_continuousAt.mpr fun t =>
    (hz.affine_rate (hW t).ne').continuousAt
  let S := Icc a b ∩ {t | m.1≤(affine (z t)).1 ∧ (affine (z t)).2=m.2}
  have hk : IsCompact S := isCompact_Icc.inter_right
    ((isClosed_le continuous_const hc.fst).inter (isClosed_eq hc.snd continuous_const))
  obtain ⟨t,ht,hm⟩ := hk.exists_isLeast ⟨b,⟨hb.le,le_rfl⟩,hb₁.le,hb₂⟩
  have hp := ha.trans_le ht.1.1
  have hr : m.1<(affine (z t)).1 := lt_of_le_of_ne ht.2.1 (fun e =>
    hz.affine_moving (hW t).ne' (by rw [Prod.ext e.symm ht.2.2,←evalu,h.zero]))
  let y := (affine (z t)).1-m.1
  have hy : affine (z t)=launch m y := (launch_at ht.2.2).symm
  have hh : ∀ s∈Ioo 0 t, affine (z s)∉markRay m := by
    rintro s hs ⟨r,hr,hv⟩
    have hy : (affine (z s)).2=m.2 := by rw [←hv];simp [launch]
    have hs' : a≤s := le_of_not_gt (fun e => (ha' _ ⟨hs.1,e⟩).ne' hy)
    have hc : m.1≤(affine (z s)).1 := by rw [←hv];exact le_add_of_nonneg_right hr.le
    exact hs.2.not_ge (hm ⟨⟨hs',hs.2.le.trans ht.1.2⟩,hc,hy⟩)
  have he := clock_hit hz hW hp hh
  rw [h₀,hy,model_field] at he
  have hy' : 0<y := sub_pos.mpr hr
  have heq := rayReturn_eq hy' he
  have hhit : HasRay p.field m x :=
    ⟨hx.1,heq.trans_gt hy',by rw [h.launch_rate];exact (mul_pos hx.1 h.upper).ne',
     by rw [heq,h.launch_rate];exact (mul_pos hy' h.upper).ne',by rwa [heq]⟩
  rw [heq]
  exact ⟨z,t,hz,hw,hp,h₀,hy,hhit,(h.roof_at u y).mp (hy ▸ (hs _ hp).2)⟩

end Well
end Chambers.Ascend