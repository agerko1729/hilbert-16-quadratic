import BinestCircle261

/-! Inward comparison using the radial disk of the earlier
cycle. The conclusion concerns an actual periodic orbit when
the trace at the mark is nonzero. -/
open Set
noncomputable section
namespace Chambers.Binest
open Chambers.Affine Wheel
variable {f g : Coeff} {p : Plane} {K : Set Plane}

theorem Circle.source (h : Circle g p K) (ht : 0 < tr g p) (hz : vel f p = 0)
    (hd : 0 < det f p) (hb : 0 < tr f p) (hs : SimpleZeros f) (hi : ¬badInfinity f)
    (he : ∀ q ∈ Disk p K, vel f q = 0 → q = p)
    (hw : ∀ q ∈ Disk p K, 0 ≤ handed g p * wedge (vel g q) (vel f q)) :
    Tests.Present (field f) p := by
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
  obtain ⟨L,hL,hp',_⟩ := ha.produces (hdG.1.symm ▸ ht) ⟨hz',hdF.2.symm ▸ hd,hdF.1.symm ▸ hb⟩ hturn
    (fun q hq => hc.moving hq.1) hN hsole
  have hr := present_push hF.inverse (show Tests.Present (field F) 0 from .inr ⟨L,hL,hp'⟩)
  rw [←hp,act_add,inv_act _ _ hM,add_neg_cancel_right] at hr
  exact hr

theorem Circle.carry (h : Circle g p K) (ht : 0 < tr g p*tr f p) (hz : vel f p = 0)
    (hd : 0 < det f p) (hs : SimpleZeros f) (hi : ¬badInfinity f)
    (he : ∀ q ∈ Disk p K, vel f q = 0 → q = p)
    (hw : ∀ q ∈ Disk p K, 0 ≤ handed g p * wedge (vel g q) (vel f q)) :
    Tests.Present (field f) p := by
  rcases mul_pos_iff.mp ht with ht|ht
  · exact h.source ht.1 hz hd ht.2 hs hi he hw
  have hh : Tests.Present (field (-f)) p := by
    refine h.rev.source (by rw [Node.neg_tr];exact neg_pos.mpr ht.1)
      (by rw [Node.neg_vel,hz,neg_zero]) (by rw [Node.neg_det];exact hd)
      (by rw [Node.neg_tr];exact neg_pos.mpr ht.2) (simple_rev hs) ?_ ?_ ?_
    · exact Node.neg_infinity hi
    · intro q hq h';rw [Node.neg_vel,neg_eq_zero] at h';exact he q hq h'
    intro q hq
    rw [neg_handed,Node.neg_vel,Node.neg_vel]
    simpa [wedge] using hw q hq
  simpa using present_rev hh

theorem carry (h : Tests.Present (field g) p) (hg : vel g p = 0)
    (ht : 0 < tr g p*tr f p) (hz : vel f p = 0) (hd : 0 < det f p)
    (hs : SimpleZeros f) (hi : ¬badInfinity f)
    (he : ∀ K, Circle g p K → ∀ q ∈ Disk p K,
      (vel f q = 0 → q = p) ∧ 0 ≤ handed g p * wedge (vel g q) (vel f q)) :
    Tests.Present (field f) p := by
  rcases h with h|⟨K,hK,hp⟩
  · rw [field_trace] at h;exact (left_ne_zero_of_mul ht.ne' h).elim
  have hc : Circle g p K := ⟨hK,hp,hg⟩
  exact hc.carry ht hz hd hs hi (fun q hq => (he _ hc q hq).1) (fun q hq => (he _ hc q hq).2)

end Chambers.Binest
