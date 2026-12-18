import ShiftSafe261
import ShiftNeg261
import CleanMove261

/-! Exhaustion of all finite pivots along a decreasing trace
comparison with four simple equilibria. -/
open Set
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine Wheel
variable {a : Pair} {i e t : ℝ} {p : Plane}

theorem RailData.two (h : a.RailData) (hi : i^2=1) (hp : vel (a.form e) p=0)
    (hd : 0<det (a.form e) p) : p=(i,0) ∨ p=(-i,0) := by
  rcases sq_eq_one_iff.mp hi with rfl|rfl
  · exact h.marks hp hd
  simpa only [neg_neg] using (h.marks hp hd).symm

theorem RailData.no_bad (h : a.RailData) (hi : i^2=1)
    (ha : tr (a.form t) (i,0) ≠ 0) (hb : tr (a.form t) (-i,0) ≠ 0) : ¬badFinite (a.form t) := by
  rintro ⟨p,hp,hd|⟨hd,ht⟩⟩
  · exact h.simple t p hp hd
  rcases h.two hi hp hd with rfl|rfl
  · exact ha ht
  exact hb ht

theorem RailData.ahead (h : a.RailData) (hi : i^2=1)
    (ha : Safe (a.form t) (i,0)) (hb : Node.Focus (jac (a.form t) (-i,0)) → Safe (a.form t) (-i,0)) :
    ¬circuit (a.form t) := by
  intro hc
  obtain ⟨N⟩ := network_of_circuit hc
  obtain ⟨hq,hl⟩ := h.inf t
  obtain ⟨p,K,hz,hf,hk,hh⟩ := anchored_network (N.interior hq (by omega)) (h.simple t) hq (a.root hi)
    (a.regular_axis h.good hi)
  have hd : 0<det (a.form t) p := by
    rw [Node.Focus,trace_jac,determinant_jac] at hf
    linarith only [hf,sq_nonneg (tr (a.form t) p)]
  rcases h.two hi hz hd with rfl|rfl
  · exact ha _ hk hh
  exact hb hf _ hk hh

theorem RailData.located (h : a.RailData) (hi : i^2=1) (hb : ¬Tests.At (a.form t) (-i,0))
    (G : Set Plane) (hG : (field (a.form t)).PeriodicOrbit G) :
    FourCycles.Surrounds G (i,0) := by
  obtain ⟨p,⟨hz,hd⟩,hs,_⟩ := FourCycles.periodic_orbit_mark hG
  rw [field_eval] at hz
  rw [field_trace,field_det] at hd
  have ha : 0<det (a.form t) p := by linarith only [hd,sq_nonneg (tr (a.form t) p)]
  rcases h.two hi hz ha with rfl|rfl
  · exact hs
  exact (hb ⟨hz,ha,.inr ⟨G,hG,hs⟩⟩).elim

def precedes (a : Pair) (i t e : ℝ) :=
  t<e ∧ 0<tr (a.form t) (i,0) ∧ 0<tr (a.form t) (-i,0)*tr (a.form e) (-i,0)

theorem Rider.absent (h : a.Rider e i) (ht : a.precedes i t e) : Absent (a.form t) (-i,0) := by
  have hi := h.sign
  have hj : (-i)^2=1 := by rwa [neg_sq]
  have hn : i≠ -i := fun hh => by
    have : i=0 := by linarith only [hh]
    rw [this] at hi;norm_num at hi
  rcases mul_pos_iff.mp ht.2.2 with hp|hp
  · exact h.toRailData.excludes hi hj hn ht.2.1 hp.1 (h.showUp ht.1 ht.2.1.le)
  exact h.toRailData.sink hj ht.1 h.regular hp.2 h.vacant

theorem Rider.no_bad (h : a.Rider e i) (ht : a.precedes i t e) : ¬badFinite (a.form t) :=
  h.toRailData.no_bad h.sign ht.2.1.ne' (left_ne_zero_of_mul ht.2.2.ne')

theorem Rider.clear (h : a.Rider e i) (ht : a.precedes i t e) :
    ¬circuit (a.form t) ∧ ∀ G, (field (a.form t)).PeriodicOrbit G → FourCycles.Surrounds G (i,0) := by
  have hb := h.absent ht
  exact ⟨h.toRailData.ahead h.sign (h.safe ht.1 ht.2.1.le) hb.safe,h.toRailData.located h.sign hb.none⟩

theorem Rider.robust (h : a.Rider e i) (ht : a.precedes i t e) : Tests.Robust (a.form t) (i,0) :=
  (h.forced ht.1.le ht.2.1).robust (h.no_bad ht) (h.toRailData.inf t).1 (h.clear ht).1 (h.clear ht).2

theorem Rider.arrive (h : a.Rider e i) (ht : a.precedes i t e)
    (hc : Tests.Clean (field (a.form t)) (i,0)) : a.form t ∈ U := by
  apply (regular_iff _).mpr
  rintro (hb|hb|hb|hb)
  · exact h.no_bad ht hb
  · exact (h.toRailData.inf t).1 hb
  · exact hc.no_neutral (h.clear ht).2 hb
  exact (h.clear ht).1 hb
end Chambers.Twin.Pair