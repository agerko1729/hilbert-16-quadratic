import SkiesRows261

/-! An affine comparison which has no zero on the swept disk
except the pivot produces a periodic image inside it. This
version allows stationary vertices on the earlier boundary. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies
open Chambers.Affine Wheel Binest Lift Rail
variable {f g : Coeff} {M : Matrix2} {u p : Plane} {N : Network g} {K : Set Plane}

theorem net_disk (h : Framed f K (extFrame M u '' N.support)) (hi : N.Interior) :
    (∀v≠0,reaches K v) ∧
    (∀x∈K ∪ inner K,x∈Disk 0 (place M u '' (affine '' N.support))) := by
  have he (v : Plane) (hv : v≠0) : reaches K v := by
    by_contra hx
    obtain ⟨r,_,q,hq,ha⟩ := h.escape v hv hx
    exact (hi _ hq).ne' (congrArg Prod.snd ha)
  have hs (v : Plane) (hv : v∈K) : v∈place M u '' (affine '' N.support) := by
    obtain ⟨_,⟨q,hq,rfl⟩,_,ha⟩ := h.witness _ hv
    exact ⟨_,mem_image_of_mem _ hq,(projected_frame _ (hi _ hq).ne').symm.trans ha⟩
  refine ⟨he,?_⟩
  intro x hx
  rcases hx with hx|hx
  · exact ⟨x,hs x hx,1,⟨zero_le_one,le_rfl⟩,by simp⟩
  by_cases hh : x=0
  · obtain ⟨r,_,hr⟩ := he (1,0) (by simp)
    exact ⟨_,hs _ hr,0,⟨le_rfl,zero_le_one⟩,by simp [hh]⟩
  obtain ⟨r,hr,hv⟩ := he x hh
  have ht : 1<r := lt_of_not_ge fun ht=>hx _ ⟨hr.le,ht⟩ hv
  exact ⟨_,hs _ hv,r⁻¹,⟨(inv_pos.mpr hr).le,(inv_lt_one_of_one_lt₀ ht).le⟩,by simp [smul_smul,hr.ne']⟩

theorem net_source (h : N.Pivot p) (hv : N.Interior) (ht : 0<tr g p)
    (hg : SimpleZeros g) (hig : ¬badInfinity g) (hz : vel f p=0)
    (hd : 0<det f p) (hb : 0<tr f p) (hs : SimpleZeros f) (hi : ¬badInfinity f)
    (he : ∀q∈Disk p (affine '' N.support),vel f q=0 → q=p)
    (hw : ∀q∈Disk p (affine '' N.support),0≤handed g p*wedge (vel g q) (vel f q)) :
    Tests.Present (field f) p := by
  let M := standard g p
  let u := -act M p
  have h₀ : determinant M=(jac g p).1.2 := determinant_standard _ _
  have hc : Node.Focus (jac g p) := by rw [Node.Focus,trace_jac,determinant_jac];exact h.focus
  have hM : determinant M≠0 := h₀.trans_ne (left_ne_zero_of_mul hc.offdiag.ne)
  let F := change M u f
  let G := change M u g
  have hF : Pushes M u f F := change_spec _ _ _ hM
  have hG : Pushes M u g G := change_spec _ _ _ hM
  have hp : act M p+u=0 := add_neg_cancel _
  obtain ⟨K,H⟩ := framed h hG hp (by change 0<determinant M*(jac g p).1.2;rw [←h₀];exact mul_self_pos.mpr hM)
  obtain ⟨hcap,hA⟩ := net_disk H hv
  have hdG := hG.eigenvalues p
  have hdF := hF.eigenvalues p
  rw [hp] at hdG hdF
  have hu (q : Plane) (hh : act M q+u∈K ∪ inner K) : q∈Disk p (affine '' N.support) := by
    apply disk_push hG
    rw [hp];exact hA _ hh
  have hsole (q : Plane) (hq : q∈closure (inner K)) (hv : vel F q=0) : q=0 := by
    obtain ⟨v,rfl⟩ := surj_frame hF q
    have hx := (H.toSweep.closure_cases hq).elim Or.inr (fun he=>Or.inl he.1)
    rw [he v (hu _ hx) ((frame_zeros hF _).mp hv),hp]
  have hturn : Within F G K := by
    intro q hq
    obtain ⟨v,rfl⟩ := surj_frame hF q
    rw [hG.forward,hF.forward,act_wedge,h₀]
    exact nonneg_of_mul_nonneg_right (by rw [←mul_assoc];exact hw _ (hu _ hq)) ht
  have hz' := (frame_zeros hF p).mpr hz
  rw [hp] at hz'
  have hrot := inward_rotor H.toRotor (hdG.1.symm ▸ ht) hz' (hdF.2.symm ▸ hd) (hdF.1.symm ▸ hb) (by
    filter_upwards [(inner_open H.closed).mem_nhds H.toSweep.origin] with q hq
    exact hturn q (.inr hq))
  have hN := Zeros.finite (leading_of_good_infinity (mt hG.inverse.infinity hig)) (simple_push hG hg)
  have hNF := Zeros.finite (leading_of_good_infinity (mt hF.inverse.infinity hi)) (simple_push hF hs)
  obtain ⟨z,hz,hsub,_⟩ := H.toSweep.winds_local hturn (fun v hv he=>(he (hcap v hv)).elim)
    hrot (hdF.2.symm ▸ hd) (hdF.1.symm ▸ hb) hN
  obtain ⟨S,hS,hs⟩ := hz.loop hNF (fun v hv ha=>hz.outside (hsole v (hsub hv) ha ▸ hv))
  have hsur := H.toSweep.center (hs.trans hsub) hS (fun v hv=>hsole v (subset_closure hv))
  exact Trine.Data.Roots.unpush hF hp (.inr ⟨S,hS,hsur⟩)

theorem net_sink (h : N.Pivot p) (hv : N.Interior) (ht : tr g p<0)
    (hg : SimpleZeros g) (hig : ¬badInfinity g) (hz : vel f p=0)
    (hd : 0<det f p) (hb : tr f p<0) (hs : SimpleZeros f) (hi : ¬badInfinity f)
    (he : ∀q∈Disk p (affine '' N.support),vel f q=0 → q=p)
    (hw : ∀q∈Disk p (affine '' N.support),0≤handed g p*wedge (vel g q) (vel f q)) :
    Tests.Present (field f) p := by
  have hh : Tests.Present (field (-f)) p := by
    refine net_source (reversed_pivot h) (fun _ hx=>hv _ ((reversed_support N).subset hx))
      (by rw [Node.neg_tr];exact neg_pos.mpr ht) (simple_rev hg) (Node.neg_infinity hig)
      (by rw [Node.neg_vel,hz,neg_zero]) (by rw [Node.neg_det];exact hd)
      (by rw [Node.neg_tr];exact neg_pos.mpr hb) (simple_rev hs) (Node.neg_infinity hi) ?_ ?_
    · rw [reversed_support]
      intro q hq h';rw [Node.neg_vel,neg_eq_zero] at h';exact he q hq h'
    rw [reversed_support]
    intro q hq
    rw [neg_handed,Node.neg_vel,Node.neg_vel]
    simpa [wedge] using hw q hq
  simpa using present_rev hh
end Chambers.Skies