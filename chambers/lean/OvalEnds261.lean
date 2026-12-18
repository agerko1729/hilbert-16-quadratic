import OvalSides261

/-! A regular leading pair and exactly two finite equilibria,
    each with positive Jacobian determinant. -/
open Set
noncomputable section
namespace Chambers.Fence
open Offset (Raw)
open Tests (chart)
variable {p : Raw} {m n : Plane}

structure Ends (p : Raw) (m n : Plane) : Prop extends Oval p where
  high : 0<m.2
  low : n.2<0
  top : vel p.make m=0
  bot : vel p.make n=0
  dm : 0<det p.make m
  dn : 0<det p.make n
  list : ∀ z, vel p.make z=0 → z=m ∨ z=n

theorem Ends.opp (h : Ends p m n) : Ends (opp p) (-n) (-m) := by
  refine ⟨h.toOval.opp,neg_pos.mpr h.low,neg_neg_of_pos h.high,by simpa using h.bot,by simpa using h.top,
    by simpa using h.dn,by simpa using h.dm,?_⟩
  intro z hz
  have he : vel p.make (-z) = 0 := by rw [←opp_vel,neg_neg];exact hz
  rcases h.list _ he with he|he
  · exact .inr (by rw [←he,neg_neg])
  exact .inl (by rw [←he,neg_neg])

namespace Ends
variable (h : Ends p m n)
include h
theorem pos (z : Plane) (hz : vel p.make z=0) : 0<det p.make z := by
  rcases h.list z hz with e|e
  · rw [e];exact h.dm
  rw [e];exact h.dn
theorem simple : SimpleZeros p.make := fun z hz => (h.pos z hz).ne'
theorem free : ¬circuit p.make := h.toOval.free h.pos
theorem fin : (zeros p.make).Finite :=
  (Set.toFinite ({m,n}:Set Plane)).subset (fun z hz => h.list z hz)
theorem upper (z : Plane) (hy : 0≤z.2) (hz : vel p.make z=0) : z=m :=
  (h.list z hz).resolve_right (fun e => h.low.not_ge (e ▸ hy))
theorem lower (z : Plane) (hz : vel p.make z=0) (hy : z.2<0) : z=n :=
  (h.list z hz).resolve_left (fun e => h.high.not_gt (e ▸ hy))
theorem lone (ht : 0≤tr p.make m) : Lone p m :=
  ⟨h.toOval,h.high,h.top,h.dm,ht,h.upper⟩
theorem forced (ht : 0<tr p.make m) : Carries p m :=
  carries_iff.mpr ((h.lone ht.le).loop ht h.fin)
theorem forced_bottom (ht : tr p.make n<0) : Carries p n :=
  carries_opp.mp (h.opp.forced (by simpa using neg_pos.mpr ht))
theorem strict (hb : p.B≠0) (hm : 0<tr p.make m) (hn : 0≤tr p.make n) : Strict (field p.make) m :=
  h.toOval.strict hb h.top h.high hm (fun z hz hy => (h.lower z hz hy).symm ▸ hn)

theorem absent (hb : 0<p.B) (hm : tr p.make m<0) (hn : 0≤tr p.make n) : ¬Carries p m := by
  have H := h.toOval.pos_strict hb h.top h.high (fun z hz hy => (h.lower z hz hy).symm ▸ hn)
  rw [Tests.spec] at H
  exact H.sink_absent h.high (by rw [←Tests.spec,field_eval];exact h.top)
    (by rw [←Tests.spec,field_trace];exact hm)
theorem absent_bottom (hb : 0<p.B) (hm : tr p.make m≤0) (hn : 0<tr p.make n) : ¬Carries p n :=
  fun hh => h.opp.absent hb (by simpa using neg_neg_of_pos hn)
    (by simpa using neg_nonneg.mpr hm) hh.opp

theorem surrounds {G} (hG : (field p.make).PeriodicOrbit G) :
    FourCycles.Surrounds G m ∨ FourCycles.Surrounds G n := by
  obtain ⟨u,⟨he,_⟩,hu,_⟩ := FourCycles.periodic_orbit_mark hG
  rw [field_eval] at he
  rcases h.list u he with hv|hv
  · exact .inl (hv ▸ hu)
  exact .inr (hv ▸ hu)
theorem surrounds_only (hz : ¬Carries p n) {G} (hG : (field p.make).PeriodicOrbit G) :
    FourCycles.Surrounds G m :=
  (h.surrounds hG).resolve_right (fun hg => hz (carries_iff.mpr ⟨G,hG,hg⟩))
theorem strong (hm : tr p.make m≠0) (hn : tr p.make n≠0) : ¬badFinite p.make := by
  rintro ⟨z,hz,hd|⟨_,ht⟩⟩
  · exact h.simple z hz hd
  rcases h.list z hz with e|e
  · exact hm (e ▸ ht)
  exact hn (e ▸ ht)
theorem regular (hm : tr p.make m≠0) (hn : tr p.make n≠0) (hc : ¬neutral p.make) : p.make∈U :=
  (regular_iff _).mpr (fun e => e.elim (h.strong hm hn) (fun e => e.elim h.toOval.infinity (fun e => e.elim hc h.free)))
theorem clean_one (hb : p.B≠0) (hm : 0<tr p.make m) (hn : 0<tr p.make n)
    (hz : ¬Carries p n) : p.make∈U :=
  h.regular hm.ne' hn.ne' ((h.strict hb hm hn.le).clean.no_neutral (fun _ hG => h.surrounds_only hz hG))
end Ends
end Chambers.Fence
