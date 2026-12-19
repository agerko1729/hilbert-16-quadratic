import LagPrevious261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Lag
open FourCycles (Params launch markRay rayReturn)
open FourCycles.Confinement (HasRay)
open Chambers.Affine Wheel
variable {f g:Coeff} {m:Plane} {S K:Set Plane} {D J:ℝ}

variable {L:Deform} {z:ℝ→Space}
def Breaks (L:Deform) (f g:Coeff) (K:Set Plane):Prop:=∀ p,L.R p∈rim K →
  DifferentiableAt ℝ L.R p ∧ 0<wedge (fderiv ℝ L.R p (vel f p)) (vel g (L.R p))
theorem Breaks.exits (he:Breaks L f g K):L.exits f g K:=fun _ hp=>⟨(he _ hp).1,.inl (he _ hp).2⟩
theorem Breaks.back (he:Breaks L f g K) (h:Guard g K) (hz:Trajectory f z) (hw:0<(z 0).2)
    (ha:affine (z 0)∈L.disk K) {t:ℝ} (ht:t<0): L.R (affine (z t))∈inner K:=by
  rcases h.closure_cases ha with ha|ha
  · exact he.exits.run h hz hw ha ht.le
  let p:=affine (z 0)
  obtain ⟨hd,hv⟩:=he p ha
  have hc:=hd.hasFDerivAt.comp_hasDerivAt 0 (hz.affine_rate hw.ne')
  have hd':HasDerivAt (fun u=>L.R (affine (z (-u))))
      (-(z 0).2 • fderiv ℝ L.R p (vel f p)) 0:=by
    simpa only [Function.comp_def,map_smul,neg_one_smul,neg_smul,one_smul] using hc.scomp_of_eq 0
      (hasDerivAt_neg 0) (neg_zero).symm
  have hk:∀ᶠ u in 𝓝[>] (0:ℝ),L.R (affine (z (-u)))∈Wheel.inner K:=by
    apply h.curve_future hd'
    · simpa only [neg_zero] using ha
    rw [neg_zero,wedge_scale₂]
    have hn:wedge (vel g (L.R p)) (fderiv ℝ L.R p (vel f p))<0:=by
      unfold wedge at hv ⊢;linarith only [hv]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos hw) hn
  obtain ⟨u,hu,hu'⟩:=(hk.and (show ∀ᶠ u in 𝓝[>] (0:ℝ),u∈Ioo 0 (-t) from
    Ioo_mem_nhdsGT (neg_pos.mpr ht))).exists
  have hh:=he.exits.run h (hz.shift (-u)) (hz.height_pos hw _) (by simpa using hu)
    (show t+u≤0 by linarith [hu'.2])
  simpa only [add_neg_cancel_right] using hh

theorem edge (h:Guard g K) (hq:0≤J)
    (hi:∀ t∈Icc 0 J,L.R (launch 0 t)∈inner K):
    ∃ D>J,L.R (launch 0 D)∉inner K ∧ ∀ t∈Icc 0 D,launch 0 t∈L.disk K:=by
  let x:=launch (0:Plane)
  have hc:Continuous x:=by unfold x launch;fun_prop
  let T:=Ici (0:ℝ) ∩ ((L.R ∘ x) ⁻¹' inner K)ᶜ
  have hT:IsClosed T:=isClosed_Ici.inter ((inner_open h.finiteSize.isClosed).preimage (L.contR.comp hc)).isClosed_compl
  obtain ⟨r,hr⟩:=((L.proper _ h.compact_inner).image continuous_fst).bddAbove
  have ht:T.Nonempty:=by
    use |r|+1
    refine ⟨by change 0≤|r|+1; positivity,?_⟩
    intro hh
    have hv:=hr (mem_image_of_mem Prod.fst (show x (|r|+1)∈L.disk K from subset_closure hh))
    simp [x,launch] at hv
    linarith only [hv,le_abs_self r]
  have hl:BddBelow T:=⟨0,fun _ ht=>ht.1⟩
  have ha:=hT.csInf_mem ht hl
  have hj:J<sInf T:=lt_of_not_ge (fun hh=>ha.2 (hi _ ⟨ha.1,hh⟩))
  refine ⟨sInf T,hj,ha.2,?_⟩
  have ho:Ico 0 (sInf T)⊆x ⁻¹' L.disk K:=by
    intro t ht
    change L.R (x t)∈closure (inner K)
    apply subset_closure
    by_contra hn
    exact ht.2.not_ge (csInf_le hl ⟨ht.1,hn⟩)
  rw [←closure_Ico (hq.trans_lt hj).ne]
  exact closure_minimal ho ((L.proper _ h.compact_inner).isClosed.preimage hc)
end Chambers.Lag