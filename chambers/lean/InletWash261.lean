import InletEbb261

/-! A weak marked source with negative active trace
    has no noncontracting marked periodic curve. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable {a:Sheet}
theorem both_negative (h:a.Valid) (k:a.Inner) (hh:a.Falling 0) (hz:0≤a.knotRate*a.σ 0):
    a.atTrace a.u 0<0 ∧ a.atTrace a.v 0<0:=by
  have he:=a.kres h k
  have hv:=mul_pos h.1.1 (sub_pos.mpr (k.2.2.trans h.sorted.2.1))
  have hp:=h.leading
  rcases hh with ⟨hs,ht⟩|⟨hs,ht⟩
  · refine ⟨?_,ht⟩
    have hu:0≤a.knotRate:=nonneg_of_mul_nonneg_left hz hs
    have hZ:a.Z≤0:=neg_nonneg.mp (he ▸ mul_nonneg hu hv.le)
    unfold Z at hZ
    have hi:a.P*a.u+a.B<0:=by linarith only [hZ,mul_pos hp (sub_pos.mpr k.2.1)]
    rw [atTrace,add_zero];exact mul_neg_of_pos_of_neg (sub_pos.mpr k.2.1) hi
  refine ⟨ht,?_⟩
  have hu:a.knotRate≤0:=nonpos_of_mul_nonneg_left hz hs
  have hZ:0≤a.Z:=neg_nonpos.mp (he ▸ mul_nonpos_of_nonpos_of_nonneg hu hv.le)
  unfold Z at hZ
  have hi:0<a.P*a.v+a.B:=by linarith only [hZ,mul_pos hp (sub_pos.mpr k.2.2)]
  rw [atTrace,add_zero];exact mul_neg_of_neg_of_pos (sub_neg.mpr k.2.2) hi
theorem both_strict (h:a.Valid) (k:a.Inner) (hu:a.atTrace a.u 0<0) (hv:a.atTrace a.v 0<0):
    Fence.Strict (field (a.F 0)) 0:=by
  have hc:=k.2.2.trans h.sorted.2.1
  have hw:a.atTrace a.w 0<0:=by
    rw [atTrace,add_zero];exact mul_neg_of_neg_of_pos (sub_neg.mpr hc) (a.highW h k)
  apply strict_of_alone h
  intro p he ht
  have hw':=(a.read he).2.symm
  have hj:=h.root he
  simp only [poles,mem_insert_iff,mem_singleton_iff] at hj
  rcases hj with e|e|e|e <;>rw [e] at hw'
  · rw [hw'];ext <;>simp [point]
  · exact ((saddle_neg k.1 hu).not_ge (hw' ▸ ht)).elim
  · exact ((saddle_neg (one_pos.trans k.2.2) hv).not_ge (hw' ▸ ht)).elim
  exact ((saddle_neg (one_pos.trans hc) hw).not_ge (hw' ▸ ht)).elim
theorem Falling.wash (hh:a.Falling 0) (h:a.Valid) (k:a.Inner) (hx:Hit.Root (a.F 0) x):Hit.slope (a.F 0,x)<0:=by
  rcases lt_or_ge (a.knotRate*a.σ 0) 0 with hn|hn
  · exact sink_slope h k hn hx
  obtain ⟨hu,hv⟩:=both_negative h k hh hn
  have hs:=both_strict h k hu hv
  have he:=(field_eval _ _).trans (a.mark 0).1
  have hr:FourCycles.Confinement.HasRay (field (a.F 0)) 0 x:=hx.1
  obtain ⟨G,hG,hP⟩:=hr.orbit he (sub_eq_zero.mp hx.2)
  have hm:peg x∈G:=Hit.launch0 x ▸ (hG.symm.subset (mem_singleton _)).1
  rw [←(Hit.slope_prop hx (a.mark _).1).2,FourCycles.Confinement.delta_eq hr he,sub_neg]
  exact hs _ (a.peg_polar (by linarith only [h.pos]) hP.periodic hm).1 _ _ hP
end Sheet
end Chambers.Sct.Inlet
