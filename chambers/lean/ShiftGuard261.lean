import ShiftLimit261
import WheelSafe261

/-! Consequences for circuits and for the persistence of
a periodic orbit on a shift. -/
open Set
noncomputable section
namespace Chambers.Wheel.Rail
open Chambers.Affine
variable {f g : Coeff} {H K : Set Plane} {p : Plane} {t : ℝ}

theorem trapped (b : Rail f) (h : Guard f H) (hr : RegularRim f H)
    (ht : 0<tr f 0) (hd : 0<det g 0) (ht' : 0<tr g 0)
    (hg : (zeros g).Finite) (hy : ∀ p, vel f p=0 → p.2=0 → 0 ≤ det f p)
    (he : Shift g f t) (he' : 0<t) :
    ∃ G, (Chambers.field g).PeriodicOrbit G ∧ FourCycles.Surrounds G 0 ∧ G ⊆ closure (inner H) := by
  have hb : ∀ p ∈ rim H, vel f p=0 → det f p<0 := fun p hp he => (hr p hp he).elim
  have hz : vel g 0=0 := by simpa [h.base,show ((0,0):Plane)=0 from rfl] using (he 0).symm
  exact h.produces ht ⟨hz,hd,ht'⟩ (b.part h hb he'.le he) hr hg (fun _ hx hv => b.untouched h hb he' he hy hx hv)

theorem vacant (b : Rail f) (h : Guard f H)
    (hs : ∀ p ∈ rim H, vel f p=0 → det f p<0) (ht : 0<tr f 0)
    (hd : 0<det g 0) (ht' : 0<tr g 0) (hf : (zeros f).Finite)
    (hy : ∀ p, vel f p=0 → p.2=0 → 0 ≤ det f p)
    (he : Shift g f t) (he' : 0<t) (hu : g ∈ Chambers.U) (hn : ¬ occupied g 0) : False := by
  have hz : vel g 0=0 := by simpa [h.base,show ((0,0):Plane)=0 from rfl] using (he 0).symm
  have hm := b.part h hs he'.le he
  have ha := inward_rotor h.toRotor ht hz hd ht'
    (Filter.Eventually.mono ((inner_open h.finiteSize.isClosed).mem_nhds h.origin) (fun _ hp => hm _ (subset_closure hp)))
  obtain ⟨z,hz',hk,_⟩ := h.winds_within ha ⟨hz,hd,ht'⟩ hm hf
  have hh (p : Plane) (hp : p ∈ closure (inner H)) (hv : vel g p=0) := b.untouched h hs he' he hy hp hv
  obtain ⟨G,hG,hp⟩ := hz'.loop (Zeros.finite (regular_of_mem hu) (simple_of_mem hu))
    (fun _ hp hv => hz'.outside (hh _ (hk hp) hv ▸ hp))
  exact hn ⟨G,Return.orbit_isolated (nonneutral hu) hG,(field_eval _ _).trans hz,
    h.center (hp.trans hk) hG (fun _ hp => hh _ (subset_closure hp))⟩

theorem contained (b : Rail f) (c : Rail g) (h : Guard f H) (hr : RegularRim f H)
    (hh : Guard g K) (hs : ∀ p ∈ rim K, vel g p=0 → det g p<0)
    (hf : f ∈ Chambers.U) (hd : 0<det f 0) (ht : 0<tr f 0) (hc : (sizes f 0).2 ≤ 1)
    (hg : (zeros g).Finite) (hy : ∀ p, vel g p=0 → p.2=0 → 0 ≤ det g p)
    (hy' : ∀ p, vel f p=0 → p.2=0 → 0 ≤ det f p)
    (he : Shift g f t) (he' : 0<t) : rim K ⊆ closure (inner H) := by
  intro p hp
  obtain ⟨r,hr',hp'⟩ := h.point (hh.nonzero hp.1)
  have hu := b.no_extension c h hr hh hs hf hd ht hc hg hy hy' he he' hp hp' hr'
  rcases hu.eq_or_lt with rfl|hu
  · simpa using Guard.rim_closure hp'
  apply subset_closure
  have hx := rim_inner hp' ⟨(inv_pos.mpr hr').le,inv_lt_one_of_one_lt₀ hu⟩
  rwa [inv_smul_smul₀ hr'.ne'] at hx

theorem separate (b : Rail f) (c : Rail g) (h : Guard f H) (hr : RegularRim f H)
    (hh : Guard g K) (hs : ∀ p ∈ rim K, vel g p=0 → det g p<0)
    (hf : f ∈ Chambers.U) (hd : 0<det f 0) (ht : 0<tr f 0) (hc : (sizes f 0).2 ≤ 1)
    (hg : (zeros g).Finite) (hy : ∀ p, vel g p=0 → p.2=0 → 0 ≤ det g p)
    (hy' : ∀ p, vel f p=0 → p.2=0 → 0 ≤ det f p)
    (he : Shift g f t) (he' : 0<t) (hK : Separate g K) : False := by
  obtain ⟨p,hp,hz⟩ := hh.knot hK
  have hu := b.contained c h hr hh hs hf hd ht hc hg hy hy' he he' hp
  have hb : ∀ p ∈ rim H, vel f p=0 → det f p<0 := fun p hp he => (hr p hp he).elim
  exact hh.nonzero hp.1 (b.untouched h hb he' he hy' hu hz)
end Chambers.Wheel.Rail
