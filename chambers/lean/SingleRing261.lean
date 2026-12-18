import SingleCall261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine Wheel
variable {a : Pair} {x e : ℝ} {K : Set Plane}
private theorem h₁ : (1:ℝ)^2=1 := by norm_num
variable (h : a.Rider e 1) (ha : angularTag (a.form 0)=1)
include h ha
theorem Rider.stop : e+a.β∈(h.toRailData.route ha).seen := by
  have hv := h.source
  rw [a.rate,mul_one] at hv
  apply h.toRailData.mark_seen ha hv
  rw [add_sub_cancel_right]
  exact ⟨a.root h₁,a.regular_axis h.good h₁,Binest.occ_present h.cycle⟩

theorem Rider.tiny (hx : 0<x) (hn : a.quantity<0) :
    ∃ t<e+a.β,∃ y<x,∃ G,(h.toRailData.route ha).Crossing t y G := by
  let L := h.toRailData.route ha
  obtain ⟨_,_,he⟩ := h.stop ha
  have hrate : tr (a.turn 0) 0=0 := a.turn_trace _
  have hdet : 0<det (a.turn 0) 0 := mark_index h.good h₁ _
  have hneg : Hopf.first (a.turn 0) 0<0 := by rw [turn,zero_sub,first_at];exact hn
  obtain ⟨_,_,hc⟩ := Hopf.cubic h.limit_rotor.base hrate hdet hneg.ne
  have ht : Tendsto (fun t => (L.F t,(0:Plane))) (𝓝[>] (0:ℝ)) (𝓝 (a.turn 0,0)) :=
    ((L.cont.tendsto 0).prodMk_nhds tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  obtain ⟨t,h₀,hnear⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 (e+a.β) from
    Ioo_mem_nhdsGT he.ht.1).and (ht.eventually (hc x hx))).exists
  have hv : t∈L.interval := ⟨h₀.1,h₀.2.trans he.ht.2⟩
  obtain ⟨G,hG,hball,_⟩ := (hnear (L.rotor _ hv).base).2 (mul_neg_of_pos_of_neg (L.trace _ hv) hneg)
  obtain ⟨y,hy⟩ := L.crossing hv hG.1.1.1 hG.1.2.2
  have hh := hball hy.rim.1
  have hb : y<x := by simpa [Metric.mem_ball,peg,Prod.dist_eq,abs_of_pos hy.positive,hy.positive.le] using hh
  exact ⟨t,h₀.2,y,hb,G,hy⟩

theorem Rider.no_ring (hn : a.quantity<0) (hk : (field (a.turn 0)).PeriodicOrbit K)
    (hs : FourCycles.Surrounds K 0) : False := by
  let L := h.toRailData.route ha
  have hd : 0<det (a.turn 0) 0 := mark_index h.good h₁ _
  have hw := periodic_guard h.limit_rotor hd hk hs
  obtain ⟨x,hx,hp⟩ := hw.peg
  obtain ⟨v,hve,y,hxy,G,hG⟩ := h.tiny ha hx hn
  obtain ⟨t,ht,htv⟩ := exists_between hG.ht.1
  have hm : t∈L.interval := ⟨ht,htv.trans hG.ht.2⟩
  have hc : Rail.Shift (a.turn 0) (L.F t) t := by
    change Rail.Shift (a.atMark 1 (0-a.β)) (a.atMark 1 (t-a.β)) t
    simpa only [sub_sub_sub_cancel_right,sub_zero] using a.mark_shift h₁ (t-a.β) (0-a.β)
  obtain ⟨f,I,hi,hx,he,he'⟩ := (Spoke.strict (L.rotor _ hm) hw hk hs hd hp
    (a.rail h.good h.skew h₁ _) hc ht.ne').1 ht
  obtain ⟨g,J,hj,hz,hf,hf'⟩ := hG.inside hm htv
  have hb : Spoke.Double (L.F t) :=
    ⟨L.simple _ hm,L.center _ hm,L.rotor _ hm,L.trace _ hm,L.good _ hm,L.one _ hm,L.lead _ hm,
    _,_,_,_,⟨hi,hj,he,he',hf,hf',_,hz.1,peg_lt hx hG.positive hxy,L.up _ hm _ hG.positive⟩⟩
  obtain ⟨_,_,k⟩ := h.stop ha
  have hu : L.F (e+a.β)=a.atMark 1 e := by change a.turn _=_;rw [turn,add_sub_cancel_right]
  have hr : L.F (e+a.β)∈U := by rw [hu];exact (a.frame h₁ _).regular.mpr h.regular
  have hn' : (sizes (L.F (e+a.β)) 0).2≤1 := by rw [hu];exact h.moved.2
  exact k.excludes hr hn' (htv.trans hve) (Spoke.Route.ok_of_bands hm hb)

end Chambers.Twin.Pair