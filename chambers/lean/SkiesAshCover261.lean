import SkiesAshCloud261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Ash
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)
open Larch (Bank Proper Sap Grove)

theorem marked (h:Bank p) (he:Bright p) (hx:Cross p (vertex p) x)
    (hd:deriv (δ p.field (vertex p)) x≤0):Mark p:=by
  have hv:=h.cool he.1 he.2
  exact ⟨Haven.necessary hv.small hv.pole hv.away hv.zero hv.pos (fun e=>(Birch.up e hx).not_ge hd),h.pole⟩
theorem up (h:Bank p) (he:Bright p) (hg:grade p≤0) (hx:Cross p (vertex p) x):
    0<deriv (δ p.field (vertex p)) x:=
  lt_of_not_ge fun hn=>(Vale.Contact.grows ⟨_,hx,hn⟩ (marked h he hx hn)).not_ge hg
structure Cover (p:Params) (y:ℝ):Prop where
  core:Vale.Core p (vertex p) y
  bound:∀x,Cross p (vertex p) x→x<y
  safe:¬circuit (model p)
theorem shelter (h:Bank p) (he:grade p=0) (ht:5<Focused.strength p) (hc:Hopf.Clean (model p) (vertex p)):
    ∃y,∀ᶠz in 𝓝 (code p),Bank (form z)→Cover (form z) y:=by
  obtain ⟨R,hR⟩:=Larch.second h.toRest he ht
  have hb:Bare (model p) (vertex p) R:=by unfold Bare;rw [model_field];exact hR
  have hk:=tag_ct (z:=code p) h.toRest.toSun
  have hu:=hk.tendsto
  change Tendsto _ _ (𝓝 (model p,vertex p)) at hu
  refine ⟨R,?_⟩
  filter_upwards [hu.eventually (hb.stays hc.zero hc.trace hc.positive),hu.eventually (hc.capture hb.1),
    hu.fst_nhds.eventually (Limit.simple_no_circuit hc.simple hc.infinite hc.nocircuit)] with z hv hh hn hg
  have hb:=hv ((evalu ..).symm.trans hg.zero)
  change Bare (model (form z)) (vertex (form z)) R at hb
  unfold Bare at hb;rw [model_field] at hb
  refine ⟨hb,fun x hx=>?_,hn⟩
  have he:(field (model (form z))).PeriodicOrbit (range hx.L.z):=by rw [model_field];exact hx.periodic
  have ht:FourCycles.launch (vertex (form z)) x∈Metric.ball (vertex (form z)) R:=(hh _ he).2 hx.launch_mem
  simpa only [Metric.mem_ball,FourCycles.Confinement.launch_dist,abs_of_pos hx.ray.pos] using ht
theorem Cover.hit (h:Cover p y) (hu:Bank p) (he:0<grade p):
    ∃x,Cross p (vertex p) x∧deriv (δ p.field (vertex p)) x≤0:=by
  obtain ⟨L,hL,ht⟩:=Basin.positive_test ((evalu ..).symm.trans hu.zero) ((Ascend.trace ..).symm.trans hu.weak)
    (by rw [←field_det,model_field];exact hu.positive) (sense hu.toRest he) h.core.1
  have hx(t)(hs:t∈Icc L y):=h.core.2.1 _ ⟨hL.1.trans_le hs.1,hs.2⟩
  obtain ⟨r,hy,he,hd⟩:=FourCycles.One.Stable.find_cross false (f:=δ p.field (vertex p)) hL.2
    (fun r hr=>((hx r hr).regular hu.zero).1.sub analyticAt_id) ⟨ht.le,h.core.2.2.le⟩
  exact ⟨_,⟨hu.zero,hu.pos,hx _ hy,sub_eq_zero.mp he⟩,hd⟩
theorem Cover.sap (h:Cover p y) (hg:Grove v p):Sap v p:=by
  obtain ⟨x,hx,hd⟩:=h.hit hg.tree hg.rise
  rcases hg.angle with he|he
  · exact Larch.sap hg he ⟨x,hx⟩
  have hm:=marked hg.tree he hx hd
  refine ⟨hg,fun z hz=>lt_of_not_ge fun hn=>Larch.before_up hm hg.rise hz hn h.core (h.bound z hz),⟨x,hx⟩,?_⟩
  obtain ⟨w,hw⟩:=hg.proper.install
  obtain ⟨k⟩:=passage hw
  rw [←hw.eq];intro hh
  exact h.safe (k.push.orbital.carry_circuit (Bautin.circuit_scale k.time.ne hh))
theorem Cover.clean (h:Cover p y) (ht:Bank p) (hv:Proper v p) (he:Bright p) (hg:grade p≤0):
    Hopf.Clean (model p) (vertex p):=by
  apply quiet ht hv h.safe
  intro G hG
  obtain ⟨x,hx⟩:=turn ht.toRest hG
  have hr(t)(hs:t∈Icc x y):=h.core.2.1 _ ⟨hx.ray.pos.trans_le hs.1,hs.2⟩
  obtain ⟨u,hu,hh,hd⟩:=FourCycles.One.Stable.find_cross false (f:=δ p.field (vertex p)) (h.bound x hx)
    (fun r hw=>((hr r hw).regular hx.zero).1.sub analyticAt_id) ⟨(sub_eq_zero.mpr hx.fix).ge,h.core.2.2.le⟩
  exact (up ht he hg ⟨ht.zero,ht.pos,hr _ hu,sub_eq_zero.mp hh⟩).not_ge hd
end Chambers.Skies.Median.Haven.Ash