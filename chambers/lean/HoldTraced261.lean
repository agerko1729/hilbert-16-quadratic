import HoldSafe261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold
open Chambers.Affine Wheel Node.Elliptic
variable {f : Coeff}

def Pressed (f : Coeff) := Protected f ∧ ∀ᶠ g in 𝓝 f,g∈Hopf.plus →
  ∃G,(field g).PeriodicOrbit G ∧ FourCycles.Surrounds G 0

def Rising (f : Coeff) := ∀p,vel f p=0 → Chambers.det f p<0 ∨ 0<Chambers.det f p ∧ 0<tr f p
theorem Apex.rising (h:Apex f) : ∀ᶠ g in 𝓝 f,g∈Hopf.plus → 0<Chambers.det g 0 ∧ Rising g := by
  have hl:=leading_of_good_infinity h.inf
  obtain ⟨b,hb,hbij⟩ := Zeros.exists_bijections hl h.simple
  have hh : ∀ᶠ g in 𝓝 f, ∀ p ∈ zeros f, p ≠ 0 →
      Chambers.det g (b p g)<0 ∨ 0<Chambers.det g (b p g) ∧ 0<tr g (b p g) := by
    apply (Zeros.finite hl h.simple).eventually_all.mpr
    intro p hp
    by_cases he : p=0
    · exact Eventually.of_forall fun _ hn => (hn he).elim
    have hc := (continuousAt_id.prodMk (hb p hp).continuous).tendsto
    rw [(hb p hp).start] at hc
    rcases lt_or_gt_of_ne (h.simple p hp) with hn|hn
    · exact (hc.eventually (Zeros.det_continuous.continuousAt.eventually_lt_const hn)).mono fun _ h _ => .inl h
    filter_upwards [hc.eventually (Zeros.det_continuous.continuousAt.eventually_const_lt hn),
      hc.eventually (Zeros.tr_continuous.continuousAt.eventually_const_lt (h.other p hp hn he).1)] with g hd ht _
    exact .inr ⟨hd,ht⟩
  have ht := (continuous_id.prodMk continuous_const : Continuous (fun g : Coeff => (g,(0:Plane)))).tendsto f
  filter_upwards [hh,hbij,ht.eventually (hb 0 h.rotor.base).unique,
    ht.eventually (Zeros.det_continuous.continuousAt.eventually_const_lt h.det)] with g hh hb he hd hg
  refine ⟨hd,?_⟩
  intro p hp
  obtain ⟨q,hq,rfl⟩ := hb.2.2 hp
  rcases eq_or_ne q 0 with rfl|hn
  · change Chambers.det g (b 0 g)<0 ∨ _
    have hv : b 0 g = 0 := he hg.1
    exact .inr (show 0<Chambers.det g (b 0 g) ∧ 0<tr g (b 0 g) from by rw [hv];exact ⟨hd,hg.2⟩)
  exact hh q hq hn
theorem Rising.good (h:Rising f): ¬badFinite f := by
  rintro ⟨q,hq,hb⟩
  rcases h _ hq with hd|⟨hd,ht⟩ <;> rcases hb with he|⟨hv,he⟩ <;> linarith
theorem Rising.surrounds (h:Rising f) (hi:¬badInfinity f) (hl:leadingTag f=0)
    (h₀:Tests.At f 0) (ht:0<tr f 0) (G:Set Plane) (hg:(field f).PeriodicOrbit G): FourCycles.Surrounds G 0 := by
  obtain ⟨q,⟨hz,hv⟩,hb,_⟩:=FourCycles.periodic_orbit_mark hg
  rw [field_eval] at hz
  rw [field_trace,field_det] at hv
  rcases eq_or_ne q 0 with rfl|hn
  · exact hb
  rcases h _ hz with hd|⟨hd,hu⟩
  · exfalso; linarith only [hv,hd,sq_nonneg (tr f q)]
  exact ((mul_pos hu ht).not_gt (Duplex.opposed ⟨hz,hd,.inr ⟨_,hg,hb⟩⟩ h₀ hn hi hl hu.ne' ht.ne')).elim
theorem Apex.traced (h:Apex f) (hp:Pressed f) : Node.Elliptic.Traced f := by
  have hc := h.safe hp.1
  have hl := leading_of_good_infinity h.inf
  have ht : Continuous (fun g => tr g 0) := by unfold tr;fun_prop
  filter_upwards [eventually_eventually_nhds.mpr hp.2,hp.2,h.rising,good_infinity_persists h.inf,
    Limit.simple_no_circuit h.simple h.inf hc,Zeros.leading_persists hl,Hopf.angular_persists h.inf]
      with k hh hm hs hi hc hl ha hk
  obtain ⟨hd,hs⟩:=hs hk
  have hl:=hl.2.trans h.nodal
  have hb:=hs.good
  refine ⟨hb,hi,hl,ha.trans h.angle,hc,?_⟩
  intro hu
  have hq:=hs.surrounds hi hl ⟨hk.1,hd,.inr (hm hk)⟩ hk.2
  have hy:Tests.Forced k 0 := by
    filter_upwards [hh,ht.continuousAt.eventually_const_lt hk.2] with y hy ht hz
    exact hy ⟨hz,ht⟩
  have hn:=(hu.clean_at hk.1 hk.2.ne' (hy.robust hb hi hc hq)).no_neutral hq
  exact (regular_iff _).mpr (by rintro (he|he|he|he) <;> contradiction)
end Chambers.Sct.Hold