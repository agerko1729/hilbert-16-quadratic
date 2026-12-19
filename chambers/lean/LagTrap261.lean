import LagHit261
import LagEdge261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Lag
open FourCycles (Params launch markRay rayReturn)
open FourCycles.Confinement (HasRay)
open Chambers.Affine Wheel
variable {f g:Coeff} {m:Plane} {S K:Set Plane} {D J:ℝ}

open Lift
variable {L:Deform}
theorem trap (h:Guard g K) (hr:Rotor f) (he:Breaks L f g K) (hp:L.pushes f K)
    (hf:(zeros f).Finite) (hd:0<det f 0) (ht:tr f 0<0) (hur:Rise (field f) 0) (hJ:0≤J)
    (hi:∀ t∈Icc 0 J,L.R (launch 0 t)∈Wheel.inner K):Prior (field f) 0 J:=by
  obtain ⟨D,hD,hout,hall⟩:=edge h hJ hi
  refine ⟨D,hD,?_⟩
  intro x hx
  let q:=launch (0:Plane) x
  have hm:q∈L.disk K:=hall x ⟨hx.1.le,hx.2⟩
  have ha:0<spin f q:=by
    have hw:0<(vel f q).2:=by rw [←field_eval];exact hur _ hx.1
    simpa [spin,wedge,q,launch] using mul_pos hx.1 hw
  obtain ⟨z,hz,hz'⟩ := Solution.complete f (up_disk q)
  have hw : 0 < (z 0).2 := by rw [hz];exact up_pos _
  have hh : affine (z 0)=q := by rw [hz,affine_up]
  have hn : Chambers.compact f (z 0) ≠ 0 := fun he => spin_move ha (hh ▸ (finite_zero hw.ne' he).2)
  have hT := hz'.trajectory hn
  have hk (t : ℝ) (ht : t≤0) : affine (z t)∈L.disk K:=by
    rcases ht.eq_or_lt with rfl|ht
    · rwa [hh]
    exact subset_closure (he.back h hT hw (hh.symm ▸ hm) ht)
  have hy : vel (-f) 0=0 ∧ 0<det (-f) 0 ∧ 0<tr (-f) 0 := by
    rw [Node.neg_vel,Node.neg_det,Node.neg_tr,hr.base,neg_zero]; exact ⟨rfl,hd,neg_pos.mpr ht⟩
  obtain ⟨a,ha',hu⟩ := energy_floor hy (reverseTrack hT) (by simpa using hw)
  let S := L.disk K ∩ {p | 0 ≤ spin f p} ∩ {p | a ≤ Collar.energy (-f) 0 p}
  have hc : Continuous (Collar.energy (-f) 0) := by
    unfold Collar.energy Collar.metric Collar.dot act;fun_prop
  have hs : Box f S := ⟨hr,((L.proper _ h.compact_inner).inter_right (isClosed_le continuous_const
    (spin_cont f))).inter_right (isClosed_le continuous_const hc),by
      intro p hp' he
      have hh := hp.sole hp'.1.1 he
      have hx : a ≤ Collar.energy (-f) 0 0 := hh ▸ hp'.2
      simp [Collar.energy,Collar.metric,Collar.dot,act_zero] at hx
      exact ha'.not_ge hx,fun _ h => h.1.2⟩
  have hu' (t : ℝ) (ht : t≤0) : affine (z t) ∈ S := by
    refine ⟨⟨hk t ht,(hp.speed hr hT hw (hh.symm ▸ ha) hk ht).le⟩,?_⟩
    change a≤Collar.energy (-f) 0 (affine (z t))
    simpa only [neg_neg] using hu (-t) (neg_nonneg.mpr ht)
  have hspin (t) (ht:t≤0):0<spin f (affine (z t)):=hp.speed hr hT hw (hh.symm ▸ ha) hk ht
  have hne (t) (ht:t≤0):affine (z t)≠0:=fun hv=>hs.moving _ (hu' t ht) (by rw [hv,hr.base])
  obtain ⟨t,y,hn,hy,hy',hret⟩:=priorHit hur hT (hT.height_pos hw) hne
    (previous hs hf hT hw hu' hspin) hx.1 hh
  exact ⟨y,hy,fun hj=>hout (hj ▸ hy' ▸ he.back h hT hw (hh.symm ▸ hm) hn),hret⟩
end Chambers.Lag