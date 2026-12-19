import JettyPush261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Jetty
open FourCycles (Params launch markRay rayReturn)
open FourCycles.Confinement (HasRay)
open Chambers.Affine Wheel Lag Lift
variable {f g:Coeff} {m:Plane} {S K:Set Plane} {D J d:ℝ} {z:ℝ→Space}
theorem earlier (h:Guard g K) (ho:0<d)
    (hf:(zeros (bias g d)).Finite) (hd:0<det (bias g d) 0) (ht:tr (bias g d) 0<0)
    (hur:Rise (field (bias g d)) 0) (hJ:0≤J)
    (hi:∀ t∈Icc 0 J,launch 0 t∈Wheel.inner K):Prior (field (bias g d)) 0 J:=by
  let f:=bias g d
  have hr:Rotor f:=h.toRotor.biased d
  obtain ⟨D,hD,hout,hall⟩:=Lag.edge (L:=plain) h hJ hi
  change launch 0 D∉Wheel.inner K at hout
  refine ⟨D,hD,?_⟩
  intro x hx
  let q:=launch (0:Plane) x
  have hm:q∈closure (Wheel.inner K):=hall x ⟨hx.1.le,hx.2⟩
  have ha:0<spin f q:=by
    have hw:0<(vel f q).2:=by rw [←field_eval];exact hur _ hx.1
    simpa [spin,wedge,q,launch] using mul_pos hx.1 hw
  obtain ⟨z,hz,hz'⟩ := Solution.complete f (up_disk q)
  have hw : 0 < (z 0).2 := by rw [hz];exact up_pos _
  have hh : affine (z 0)=q := by rw [hz,affine_up]
  have hn : Chambers.compact f (z 0) ≠ 0 := fun he => spin_move ha (hh ▸ (finite_zero hw.ne' he).2)
  have hT := hz'.trajectory hn
  have hk (t : ℝ) (ht : t≤0) : affine (z t)∈closure (Wheel.inner K):=by
    rcases ht.eq_or_lt with rfl|ht
    · rwa [hh]
    exact subset_closure (back h ho hT hw (hh.symm ▸ hm) (hh.symm ▸ ha) ht)
  have hy : vel (-f) 0=0 ∧ 0<det (-f) 0 ∧ 0<tr (-f) 0 := by
    rw [Node.neg_vel,Node.neg_det,Node.neg_tr,hr.base,neg_zero]; exact ⟨rfl,hd,neg_pos.mpr ht⟩
  obtain ⟨a,ha',hu⟩ := energy_floor hy (reverseTrack hT) (by simpa using hw)
  let S := closure (Wheel.inner K) ∩ {p | a ≤ Collar.energy (-f) 0 p}
  have hc : Continuous (Collar.energy (-f) 0) := by
    unfold Collar.energy Collar.metric Collar.dot act;fun_prop
  have hs : Box f S := h.shell ho.ne' (h.compact_inner.inter_right (isClosed_le continuous_const hc))
    inter_subset_left (by
      intro hp
      have hx : a ≤ Collar.energy (-f) 0 0 := hp.2
      simp [Collar.energy,Collar.metric,Collar.dot,act_zero] at hx
      exact ha'.not_ge hx)
  have hu' (t : ℝ) (ht : t≤0) : affine (z t) ∈ S := by
    refine ⟨hk t ht,?_⟩
    change a≤Collar.energy (-f) 0 (affine (z t))
    simpa only [neg_neg] using hu (-t) (neg_nonneg.mpr ht)
  have hne (t) (ht:t≤0):affine (z t)≠0:=fun hv=>hs.moving _ (hu' t ht) (by rw [hv,hr.base])
  have hspin (t) (ht:t≤0):0<spin f (affine (z t)):=by
    rcases ht.eq_or_lt with rfl|ht
    · rwa [hh]
    rw [show f=bias g d from rfl,bias_spin]
    exact h.positive (back h ho hT hw (hh.symm ▸ hm) (hh.symm ▸ ha) ht) (hne t ht.le)
  obtain ⟨t,y,hn,hy,hy',hret⟩:=priorHit hur hT (hT.height_pos hw) hne
    (previous hs hf hT hw hu' hspin) hx.1 hh
  exact ⟨y,hy,fun hj=>hout (hj ▸ hy' ▸ back h ho hT hw (hh.symm ▸ hm) (hh.symm ▸ ha) hn),hret⟩
end Chambers.Jetty