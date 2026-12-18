import CrowdRefocus261
/-! Cross the weak angle backwards. A new small cycle and an
old enclosing one force two cycles on the back side and
therefore a strictly expanding saddle there. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine Wheel
open SecPair.Base
variable {P : SecPair.Base} {t : ℝ}

theorem Lobe.no_reverse (w : Lobe P) (hf : 0<P.first)
    (ha : ∀ᶠ s in 𝓝[>] (0:ℝ),tr ((Crowd.twin P).F (s/2)) (Wheel.peg 1)≤0) :
    t∉w.path.seen := by
  rintro ⟨x,K,h⟩
  obtain ⟨H,hH,hM⟩ := counterSpin_orbit h.periodic h.marked
  have hD : 0<det (counterSpin (P.F t)) 0 := by
    rw [counterSpin,Node.neg_det,←flipY_zero,reflect_det];exact w.source_index _
  have b := periodic_guard (counterSpin_rotor (w.path.rotor _ h.ht)) hD hH hM
  obtain ⟨ε,hε,hsmall⟩ := Metric.mem_nhds_iff.mp ((inner_open b.finiteSize.isClosed).mem_nhds b.origin)
  let Q := Crowd.twin P
  have hw := w.twin
  have hn : Hopf.first Q.W 0<0 := by rw [Q.value,twin_first];exact neg_neg_of_pos hf
  obtain ⟨R,_,hR⟩ := Hopf.cubic hw.mark.zero (SecWeak.origin ..).2.1 hw.mark.det hn.ne
  have hc : Tendsto (fun t => (Q.F t,(0:Plane))) (𝓝[>] (0:ℝ)) (𝓝 (Q.W,0)) := by
    rw [←Q.begin]
    exact ((hw.path.cont.prodMk continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
  have hs : ∀ᶠ s in 𝓝[>] (0:ℝ), s∈hw.path.interval := Ioo_mem_nhdsGT Q.length
  obtain ⟨s,⟨hs,hh⟩,hneg⟩ := ((hs.and (hc.eventually (hR ε hε))).and ha).exists
  obtain ⟨G,hG,hball,_⟩ := (hh (hw.path.rotor _ hs).base).2 (mul_neg_of_pos_of_neg (hw.path.trace _ hs) hn)
  obtain ⟨y,hy⟩ := hw.path.crossing hs hG.1.1.1 hG.1.2.2
  have hz : s/2<s := half_lt_self hs.1
  have hi : s/2∈hw.path.interval := ⟨half_pos hs.1,hz.trans hs.2⟩
  have he := w.across hi h.ht
  have hr := RegularRim.of_orbit hH
  have hj := hw.rising hz
  have hb : Bands (Q.F (s/2)) (counterSpin (P.F t)) (Q.F s) H G :=
    ⟨b,hy.guard,he.beyond hr,he.out_push b hr,hj.enters hy.regular,hj.pull hy.guard hy.regular,
      _,hy.rim.1,hsmall (hball hy.rim.1),hw.path.speed hi ⟨hy.positive,hy.below⟩⟩
  let L := hw.path
  have ht : Doubled (Q.F (s/2)) := ⟨L.simple _ hi,L.center _ hi,L.rotor _ hi,L.trace _ hi,
    L.good _ hi,L.one _ hi,L.lead _ hi,L.full _ hi,⟨_,L.saddle _ hi,L.index _ hi⟩,_,_,_,_,hb⟩
  exact hneg.not_gt (ht.positive (L.saddle _ hi) (L.index _ hi))

theorem Lobe.repels (w : Lobe P) (hd : 0<P.d) (hf : 0<P.first) : t∉w.path.seen := by
  apply w.no_reverse hf
  have hc : Continuous (fun s : ℝ => tr ((Crowd.twin P).F (s/2)) (Wheel.peg 1)) :=
    Zeros.tr_continuous.comp ((w.twin.path.cont.comp (continuous_id.div_const 2)).prodMk continuous_const)
  have he : tr ((Crowd.twin P).F (0/2)) (Wheel.peg 1)<0 := by
    simpa [flow,twin_d] using hd
  filter_upwards [(hc.continuousAt.eventually_lt_const he).filter_mono nhdsWithin_le_nhds] with s hs
  exact hs.le

theorem Lobe.earlier (w : Lobe P) {s : ℝ} (ht : t∈w.path.seen) (hs : 0<s) (hb : s<t) :
    ∀ᶠ Q in 𝓝 P, ∀ b : Lobe Q,s∈b.path.seen := by
  obtain ⟨x,K,h⟩ := ht
  have hi : s∈w.path.interval := ⟨hs,hb.trans h.ht.2⟩
  have ha := (w.rising hb).near h.guard h.regular (w.path.rotor _ hi)
  have hc : Continuous (fun Q : SecPair.Base => Q.F s) :=
    SaddleForm.left_cont contW (by unfold B SecPair.Base.x u;fun_prop)
  filter_upwards [(hc.tendsto P).eventually ha,contStop.continuousAt.eventually_const_lt
    (show s<P.stop from hi.2)] with Q he hh b
  have hi : s∈b.path.interval := ⟨hs,hh⟩
  have hr := b.path.rotor _ hi
  obtain ⟨G,hG,_,hm⟩ := h.guard.pull_orbit hr (he hr.base).1 (he hr.base).2 (b.path.trace _ hi)
    (b.path.center _ hi) (Zeros.finite (leading_of_good_infinity (b.path.good _ hi)) (b.path.simple _ hi))
  obtain ⟨y,hy⟩ := b.path.crossing hi hG hm
  exact ⟨y,G,hy⟩

theorem Edge.no_seen (h : Edge P) : t∉h.1.path.seen := by
  intro hk
  have ht : 0<t := by obtain ⟨_,_,b⟩ := hk;exact b.ht.1
  have he := h.1.earlier hk (half_pos ht) (half_lt_self ht)
  have hv := dial_limit P
  rw [h.2.2] at hv
  have hv := hv.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  obtain ⟨s,⟨w,hw⟩,hs⟩ := ((hv.eventually (h.1.near.and he)).and eventually_mem_nhdsWithin).exists
  exact w.repels h.2.1 ((dial_first h.side.2.2.ne' s).symm ▸ (show 0<s from hs)) (hw w)

theorem Ready.negative (h : Ready P) (hd : 0<P.d) : P.first<0 := by
  obtain ⟨w,_,t,x,K,_,_,_,ht,_⟩ := h
  have ha : t∈w.path.seen := ⟨x,K,ht⟩
  rcases lt_trichotomy P.first 0 with hf|hf|hf
  · exact hf
  · exact ((show Edge P from ⟨w,hd,hf⟩).no_seen ha).elim
  exact (w.repels hd hf ha).elim
end Chambers.Fence.Crowd
