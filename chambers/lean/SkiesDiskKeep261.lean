import SkiesBound261

/-! Retaining a compact disk through affine trapping steps. -/
open Set Function
noncomputable section
namespace Chambers.Skies
open Chambers.Affine Wheel Binest
variable {f g : Coeff} {p : Plane} {K L : Set Plane}

theorem disk_sub (hi : L⊆Disk p K) : Disk p L⊆Disk p K := by
  rintro _ ⟨v,hv,t,ht,rfl⟩
  obtain ⟨q,hq,r,hr,rfl⟩ := hi hv
  refine ⟨q,hq,t*r,⟨mul_nonneg ht.1 hr.1,mul_le_one₀ ht.2 hr.1 hr.2⟩,?_⟩
  rw [add_sub_cancel_left,smul_smul]

theorem disk_compact (hc : Circle f p K) : IsCompact (Disk p K) := by
  have hk : IsCompact K := by
    obtain ⟨z,hz,_,⟨T,hT,ht⟩,rfl⟩ := hc.orbit
    have hv : Continuous z := continuous_iff_continuousAt.mpr fun t=>(hz t).continuousAt
    have he : z '' Icc 0 T=range z := by
      refine Subset.antisymm (image_subset_range _ _) ?_
      rintro _ ⟨t,rfl⟩
      obtain ⟨u,hu,he⟩ := ht.exists_mem_Ioc hT t 0
      exact ⟨u,⟨hu.1.le,by simpa using hu.2⟩,he.symm⟩
    rw [←he];exact isCompact_Icc.image hv
  let Q := fun v:Plane×ℝ=>p+v.2 • (v.1-p)
  have he : Disk p K=Q '' (K ×ˢ Icc 0 1) := by
    ext x
    constructor
    · rintro ⟨v,hv,t,ht,rfl⟩;exact ⟨(v,t),⟨hv,ht⟩,rfl⟩
    rintro ⟨⟨u,r⟩,⟨hu,hr⟩,rfl⟩;exact ⟨u,hu,r,hr,rfl⟩
  rw [he];exact (hk.prod isCompact_Icc).image (by unfold Q;fun_prop)

theorem source_retain (h : Circle g p K) (ht : 0 < tr g p) (hz : vel f p = 0)
    (hd : 0 < det f p) (hb : 0 < tr f p) (hs : SimpleZeros f) (hi : ¬badInfinity f)
    (he : ∀ q ∈ Disk p K, vel f q = 0 → q = p)
    (hw : ∀ q ∈ Disk p K, 0 ≤ handed g p * wedge (vel g q) (vel f q)) :
    ∃L,Circle f p L ∧ Disk p L⊆Disk p K := by
  let M := standard g p
  let u := -act M p
  have h₀ : determinant M = (jac g p).1.2 := determinant_standard _ _
  have hM : determinant M ≠ 0 := h₀.trans_ne (left_ne_zero_of_mul h.focus.offdiag.ne)
  let F := change M u f
  let G := change M u g
  have hF : Pushes M u f F := change_spec _ _ _ hM
  have hG : Pushes M u g G := change_spec _ _ _ hM
  have hp : act M p+u = 0 := add_neg_cancel _
  have hg := rotor_push h.zero h.focus hG hp (by rw [←h₀]; exact mul_self_pos.mpr hM)
  have hc := h.push hG
  rw [hp] at hc
  let C := place M u '' K
  have hdG := (hG.eigenvalues p)
  have hdF := (hF.eigenvalues p)
  rw [hp] at hdG hdF
  have ha : Guard G C := periodic_guard hg (hdG.2.symm ▸ focus_index h.focus) hc.orbit hc.around
  have hu (q : Plane) (hh : act M q+u ∈ closure (inner C)) : q ∈ Disk p K := by
    apply disk_push hG
    rw [hp];exact on_disk ha hh
  have hsole (q : Plane) (hq : q ∈ closure (inner C)) (hv : vel F q = 0) : q = 0 := by
    obtain ⟨v,rfl⟩ := surj_frame hF q
    rw [he v (hu _ hq) ((frame_zeros hF _).mp hv),hp]
  have hturn : Comparison F G C := by
    intro q hq
    obtain ⟨v,rfl⟩ := surj_frame hF q
    rw [hG.forward,hF.forward,act_wedge,h₀]
    exact nonneg_of_mul_nonneg_right (by rw [←mul_assoc];exact hw _ (hu _ hq)) ht
  have hz' := (frame_zeros hF p).mpr hz
  rw [hp] at hz'
  have hN := Zeros.finite (leading_of_good_infinity (fun hn => hi (hF.inverse.infinity hn))) (simple_push hF hs)
  obtain ⟨L,hL,hp',hL'⟩ := ha.produces (hdG.1.symm ▸ ht) ⟨hz',hdF.2.symm ▸ hd,hdF.1.symm ▸ hb⟩ hturn
    (fun q hq => hc.moving hq.1) hN hsole
  have hl : Circle F 0 L := ⟨hL,hp',hz'⟩
  have hr := hl.push hF.inverse
  rw [←hp,act_add,inv_act _ _ hM,add_neg_cancel_right] at hr
  refine ⟨_,hr,disk_sub ?_⟩
  rintro _ ⟨v,hv,rfl⟩
  apply hu
  simpa only [place,act_add,act_neg,act_inv _ _ hM,neg_add_cancel_right] using hL' hv

theorem sink_retain (h : Circle g p K) (ht : tr g p<0) (hz : vel f p = 0)
    (hd : 0 < det f p) (hb : tr f p<0) (hs : SimpleZeros f) (hi : ¬badInfinity f)
    (he : ∀q∈Disk p K,vel f q=0 → q=p)
    (hw : ∀q∈Disk p K,0≤handed g p*wedge (vel g q) (vel f q)) :
    ∃L,Circle f p L ∧ Disk p L⊆Disk p K := by
  have hh : ∃L,Circle (-f) p L ∧ Disk p L⊆Disk p K := by
    refine source_retain h.rev (by rw [Node.neg_tr];exact neg_pos.mpr ht)
      (by rw [Node.neg_vel,hz,neg_zero]) (by rw [Node.neg_det];exact hd)
      (by rw [Node.neg_tr];exact neg_pos.mpr hb) (simple_rev hs) (Node.neg_infinity hi) ?_ ?_
    · intro q hq h';rw [Node.neg_vel,neg_eq_zero] at h';exact he q hq h'
    intro q hq
    rw [neg_handed,Node.neg_vel,Node.neg_vel];simpa [wedge] using hw q hq
  obtain ⟨L,hL,hL'⟩ := hh
  exact ⟨L,by simpa only [neg_neg] using hL.rev,hL'⟩

end Chambers.Skies