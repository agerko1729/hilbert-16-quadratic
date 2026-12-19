import LagPrior261
import LagPrevious261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Lag
open FourCycles (Params launch markRay rayReturn)
open FourCycles.Confinement (HasRay)
open Chambers.Affine Wheel
variable {f g:Coeff} {m:Plane} {S K:Set Plane} {D J:ℝ}

open Ascend (clock_hit launch_at)
variable {x : ℝ} {z:ℝ→Space}
theorem before (h : Rise (field f) m) (hz : Trajectory f z) (hw : 0<(z 0).2)
    (hx : 0<x) (h₀ : affine (z 0)=launch m x) :
    ∃ d, d<0 ∧ ∀ t∈Ioo d 0, (affine (z t)).2<m.2 := by
  have hv : HasDerivAt (fun t => (affine (z t)).2) ((z 0).2*(vel f (affine (z 0))).2) 0 :=
    (hz.affine_rate hw.ne').snd
  let y := fun t => (affine (z t)).2-m.2
  have hpos : 0<deriv y 0 := by
    rw [(hv.sub_const _).deriv,h₀,←field_eval]
    exact mul_pos hw (h _ hx)
  have he : y 0=0 := by simp [y,h₀,launch]
  have hh := eventually_nhdsWithin_sign_eq_of_deriv_pos hpos he
  have hr : ∀ᶠ t in 𝓝[<] (0:ℝ), (affine (z t)).2<m.2 := by
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hn
    exact sub_neg.mp (sign_eq_neg_one_iff.mp (ht.trans (sign_neg (sub_neg.mpr hn))))
  exact mem_nhdsLT_iff_exists_Ioo_subset.mp hr

theorem priorHit (h:Rise (field f) m) (hz:Trajectory f z)
    (hw:∀ t,0<(z t).2) (he:∀ t≤0, affine (z t)≠m)
    (hprev:∃ t, t<0 ∧ m.1<(affine (z t)).1 ∧ (affine (z t)).2=m.2)
    (hx:0<x) (h₀:affine (z 0)=launch m x) :
    ∃ t y, t<0 ∧ 0<y ∧ affine (z t)=launch m y ∧
      (field f).FirstHit (markRay m) (launch m y) (launch m x) := by
  obtain ⟨a,ha,ha₁,ha₂⟩ := hprev
  obtain ⟨b,hb,hb'⟩ := before h hz (hw _) hx h₀
  have hc : Continuous (affine ∘ z) := continuous_iff_continuousAt.mpr fun t =>
    (hz.affine_rate (hw t).ne').continuousAt
  let S := Icc a b ∩ {t | m.1≤(affine (z t)).1 ∧ (affine (z t)).2=m.2}
  have hk : IsCompact S := isCompact_Icc.inter_right
    ((isClosed_le continuous_const hc.fst).inter (isClosed_eq hc.snd continuous_const))
  have hi : a∈S := ⟨⟨le_rfl,le_of_not_gt (fun e => (hb' _ ⟨e,ha⟩).ne ha₂)⟩,ha₁.le,ha₂⟩
  obtain ⟨t,ht,hm⟩ := hk.exists_isMaxOn ⟨_,hi⟩ continuous_id.continuousOn
  have hneg := ht.1.2.trans_lt hb
  have hpos := lt_of_le_of_ne ht.2.1 (fun e => he _ hneg.le (Prod.ext e.symm ht.2.2))
  have h₁ := (launch_at ht.2.2).symm
  have hh : ∀ s∈Ioo t 0, affine (z s)∉markRay m := by
    rintro s hs ⟨r,hr,hv⟩
    have hy : (affine (z s)).2=m.2 := by rw [←hv];simp [launch]
    have hs' : s≤b := le_of_not_gt (fun e => (hb' _ ⟨e,hs.2⟩).ne hy)
    have hc : m.1≤(affine (z s)).1 := by rw [←hv];exact le_add_of_nonneg_right hr.le
    exact hs.1.not_ge (hm ⟨⟨ht.1.1.trans hs.1.le,hs'⟩,hc,hy⟩)
  have hr := clock_hit hz hw hneg hh
  rw [h₁,h₀] at hr
  exact ⟨t,_,hneg,sub_pos.mpr hpos,h₁,hr⟩

end Chambers.Lag
