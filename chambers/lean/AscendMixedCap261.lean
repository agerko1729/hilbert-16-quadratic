import AscendMixedRegion261
import AscendMixedLimit261
import EquatorLimit261

/-! Every complete limiting trajectory on the boundary of the
mixed sector converges forward to one of its two saddles. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Flight
open FourCycles (Params)
variable {p : Params} (u : Flight p) {v : Space} {z : ℝ → Space}

theorem inside_cap (h : v∈u.inside) : 0<v.1.2 ∧ v.1.1≤u.tangent (affine v).2*v.1.2+off p*v.2 := by
  obtain ⟨hw,hy,hs⟩ := h
  have hd : 0<dip p := div_pos u.good.force (by linarith [u.good.positive])
  have hb : (affine v).1≤u.tangent (affine v).2*(affine v).2+off p := by
    unfold span at hs
    apply le_of_mul_le_mul_right _ hy
    linarith only [hs,hd]
  change v.1.1/v.2≤u.tangent (affine v).2*(v.1.2/v.2)+off p at hb
  rw [div_le_iff₀ hw,add_mul,mul_assoc,div_mul_cancel₀ _ hw.ne'] at hb
  exact ⟨(div_pos_iff_of_pos_right hw).mp hy,hb⟩

theorem limit_cap (hv : v∈closure u.inside) (hw : v.2=0) :
    0≤v.1.2 ∧ v.1.1≤slope u.b*v.1.2 := by
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp hv
  have hh := fun n => u.inside_cap (hz n)
  have hy := ge_of_tendsto (continuous_fst.snd.continuousAt.tendsto.comp ht)
    (Eventually.of_forall fun n => (hh n).1.le)
  have hr := (weighed u.end_high u.tangent_bound ht hw hy
    (Eventually.of_forall (fun n => ⟨(hz n).1,(hz n).2.1⟩))).add
    ((continuous_snd.continuousAt.tendsto.comp ht).const_mul (off p))
  rw [hw,mul_zero,add_zero] at hr
  exact ⟨hy,le_of_tendsto_of_tendsto (continuous_fst.fst.continuousAt.tendsto.comp ht) hr
    (Eventually.of_forall fun n => (hh n).2)⟩

theorem fixed_cap (hv : v∈closure u.inside) (hw : v.2=0) (hd : v∈disk)
    (he : compact (model p) v=0) : v=west ∨ v=u.b := by
  obtain ⟨hy,hr⟩ := u.limit_cap hv hw
  rcases hy.eq_or_lt with e|hy
  · rcases yaxis v hd hw e.symm with he|rfl
    · exact .inl he
    norm_num [east] at hr
  right
  have ha := Affine.angular_zero (p:=v.1) ((congrArg (compact (model p))
    (show (v.1,0)=v from Prod.ext rfl hw.symm)).trans he)
  have hh : p.k*v.1.1^2-v.1.1*v.1.2=p.C*v.1.2^2 := by
    apply mul_left_cancel₀ hy.ne'
    simp [ang,hom,model] at ha
    unfold Params.k;linarith only [ha]
  have hroot : p.k*(slope v)^2-slope v=p.C := by
    unfold slope;field_simp;linarith only [hh]
  have hk : 0<p.k := sub_pos.mpr u.good.upper
  obtain ⟨_,hc,hb,_⟩ := u.north.shape hk u.good.endneg
  have hle : slope v≤slope u.b := (div_le_iff₀ hy).mpr hr
  have hneg := mul_le_mul_of_nonneg_left hle hk.le
  have hs : slope u.b=slope v := by
    apply sub_eq_zero.mp
    refine (mul_eq_zero.mp (show (slope u.b-slope v)*(p.k*(slope u.b+slope v)-1)=0 from ?_)).resolve_right ?_
    · linarith only [hc,hroot]
    linarith only [hb,hneg]
  have h₁ : Affine.sq u.b.1=1 := by simpa [Affine.sq,u.north.pole] using u.north.rest.1.1
  have h₂ : Affine.sq v.1=1 := by simpa [Affine.sq,hw] using hd.1
  unfold slope at hs
  rw [div_eq_div_iff u.north.upper.ne' hy.ne'] at hs
  rcases Equator.antipodal h₁ h₂ (show Affine.wedge u.b.1 v.1=0 by unfold Affine.wedge;linarith) with he|he
  · exact Prod.ext he (hw.trans u.north.pole.symm)
  rw [he] at hy
  exact (u.north.upper.not_gt (neg_pos.mp hy)).elim

theorem boundary_end (hf : (Limit.fixed (model p)).Finite) (hz : Solution (model p) z)
    (hc : ∀ t, z t∈closure u.inside) (h₀ : z 0∉u.inside) :
    Tendsto z atTop (𝓝 west) ∨ Tendsto z atTop (𝓝 u.b) := by
  by_cases hp : 0<(z 0).2
  · obtain ⟨a,ha⟩ := (u.inside_limit (hc _) (hz.mem _) hp).resolve_left h₀
    have hs := (u.arc.orbit.solution.shift a).unique hz (s:=0) (by simpa using ha)
    rw [←hs]
    exact .inr (u.arc.stop.comp (tendsto_atTop_add_const_right _ _ tendsto_id))
  have hw : ∀ t, (z t).2=0 := by
    intro t
    apply le_antisymm _ (hz.mem t).2
    by_contra! ht
    by_cases hz' : compact (model p) (z 0)=0
    · rw [hz.const_of_zero hz'] at ht
      exact hp ht
    exact hp ((hz.trajectory hz').height_pos ht 0)
  have he : ∀ v∈Limit.omega z, v.2=0 := Wheel.omega_sub
    (isClosed_eq continuous_snd continuous_const) (Eventually.of_forall hw)
  obtain ⟨a,ha,hz',ht⟩ := Limit.end_eq hz (Limit.equator_end hz hf he)
  have h₁ := isClosed_closure.mem_of_tendsto ht (Eventually.of_forall hc)
  have h₂ : a.2=0 := (isClosed_eq continuous_snd continuous_const).mem_of_tendsto ht (Eventually.of_forall hw)
  rcases u.fixed_cap h₁ h₂ ha hz' with rfl|rfl
  · exact .inl ht
  exact .inr ht

end Chambers.Bautin.Sky.Flight
