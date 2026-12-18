import StressResultant261
/-! Passage to limiting endpoints on the invariant
line and the strict trace signs of the other marks. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd.Stress
open Chambers.Affine Wheel
open Bench (lamp cone bias Lit)
variable {P : SecPair.Base} {f : Coeff}

theorem Box.lit (h : Box P) (w : Lobe P) : Lit P := by
  intro z hz
  by_contra! ht
  have hr : 0<lamp P P.r:=Bench.lamp_at w
  have hs:=Bench.cone_at w
  have hd : P.d<0 := by
    refine h.trace.lt_of_ne ?_
    intro hd;unfold lamp at ht;rw [hd,zero_mul,zero_add] at ht;exact h.hot.not_ge ht
  let x := -bias P/P.d
  have he : 0<cone P x := by
    apply pos_of_mul_pos_right (a:=P.d^2) _ (sq_nonneg _)
    rw [show P.d^2*cone P x=D P by unfold D cone x;field_simp [hd.ne];ring]
    exact h.D_pos w.peg
  have ha : P.r<x := by unfold x;rw [lt_div_iff_of_neg hd];unfold lamp at hr;linarith only [hr]
  have hb : x≤z := by unfold x;rw [div_le_iff_of_neg hd];unfold lamp at ht;linarith only [ht]
  have hh : (z-P.r)*cone P x=(z-x)*cone P P.r+(x-P.r)*cone P z-P.a*(z-P.r)*(x-P.r)*(z-x) := by
    unfold cone;ring
  have hc:=sub_pos.mpr (ha.trans_le hb)
  have hv:=mul_pos hc he
  rw [hh] at hv
  exact hv.not_ge (sub_nonpos.mpr ((add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb) hs.le)
    (mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr ha).le hz)).trans
    (mul_nonneg (mul_pos (mul_pos w.peg hc) (sub_pos.mpr ha)).le (sub_nonneg.mpr hb))))

theorem transparent (w : Lobe P) (h : Lit P) (hr : P.r<0) (ha : 0<landing P) :
    Clear P.W 0 := w.chart_clear ha (Bench.dark w h) (fun he=>((w.offset_nonneg ha hr.le).not_gt he).elim)

theorem Panel.clear (p : Panel P) : Clear P.W 0 := transparent p.toLobe (p.box.lit p.toLobe) p.side p.seat

theorem hatch_first (w : Lobe P) (hf : P.first<0) : Hatched P.W := by
  have hh:=P.value.trans_lt hf
  obtain ⟨R,hR,h⟩:=Hopf.cubic w.mark.zero (SecWeak.origin ..).2.1 w.mark.det hh.ne
  have ht:=(continuous_id.prodMk continuous_const : Continuous (fun g : Coeff=>(g,(0:Plane)))).tendsto P.W
  filter_upwards [ht.eventually (h _ hR)] with g hg hp
  obtain ⟨G,hG,_⟩:=(hg hp.1).2 (mul_neg_of_pos_of_neg hp.2 hh)
  exact ⟨G,hG.1.1.1,hG.1.2.2⟩

theorem axis_available (w : Lobe P) (hr : 0<P.r) (ha : landing P=0) (hf : P.first<0) :
    Hopf.available P.W := by
  obtain ⟨hg,_,he,hb⟩:=w.clear_axis hr ha
  let k:=w.at_zero
  have hu:=k.push
  have hrot : Rotor P.W := SecWeak.rotor ..
  have hm := w.mark.push hu
  have hp:=rotor_high hu k.direct hrot
  have ho : Only P.W 0 := Only.pull hu (fun _=>line_only hg hm hp hb.ne')
  have hi:=w.inf
  have hs:=w.simple
  have hn : ¬circuit P.W := by
    apply mt hu.orbital.carry_circuit
    apply line_free (mt hu.inverse.infinity hi) ((Node.Elliptic.direct_tags hu hi k.direct).2.symm.trans w.dir)
      (Wheel.simple_push hu hs) (w.full.push hu) hg (congrArg Prod.snd he) ((hu.eigenvalues (1,0)).2.trans_lt w.post.2)
    intro z hz hd
    obtain ⟨q,rfl⟩ := Wheel.surj_frame hu z
    rw [(hu.eigenvalues q).2] at hd
    rw [w.solo q ((Wheel.frame_zeros hu q).mp hz) hd.le]
  have hh:=hatch_first w hf
  have hc := (ho.push hu).relative k.model hp (Wheel.simple_push hu hs)
    (mt hu.inverse.orbital.carry_circuit hn) hb.ne' hu k.direct
  have ht : Continuous (fun g => tr g 0) := by unfold tr;fun_prop
  have hv := (continuous_id.prodMk continuous_const : Continuous (fun g : Coeff=>(g,(0:Plane)))).tendsto P.W
  filter_upwards [hh.near,hc,hrot.near,w.full.near hi hs,hv.eventually
    (ho.near_finite hi hs hrot.base), good_infinity_persists hi,Limit.simple_no_circuit hs hi hn,
    hv.eventually (Zeros.det_continuous.continuousAt.eventually_const_lt w.mark.det)]
    with k hh hu hr hs hf hi hc hd hk
  apply hu.regular (hr hk.1) hs (hf hk.1 hk.2.ne') hi hc hd _ hk.2.ne'
  filter_upwards [hh,ht.continuousAt.eventually_const_lt hk.2] with y hy ht hz
  exact hy ⟨hz,ht⟩

theorem cont_twin : Continuous twin := by
  unfold twin SecPair.Base.x SecPair.Base.r SecPair.Base.u SecPair.Base.v;fun_prop

theorem axis_end (w : Lobe P) (hr : P.r<0) (ha : landing P=0) (hf : 0<P.first)
    (hp : ∃ᶠ Q in 𝓝 P,Hopf.approaches f (twin Q).W) : Landed f := by
  have hx : 0<(twin P).r:=neg_pos.mpr hr
  have hh:=(twin_seat P).trans ha
  have hv := axis_available w.twin hx hh ((twin_first P).trans_lt (neg_neg_of_pos hf))
  obtain ⟨g,hg⟩:=hv.exists (SecWeak.origin ..).1 (SecWeak.origin ..).2.1
  obtain ⟨R,hf',hg'⟩:=(hp.and_eventually (((SecPair.Base.contW.comp cont_twin).tendsto P).eventually hg.near)).exists
  exact w.twin.axis_join hx hh (hg.prepend (hf'.unique hg' (SecWeak.origin ..).1 (SecWeak.origin ..).2.1))
end Chambers.Fence.Crowd.Stress
