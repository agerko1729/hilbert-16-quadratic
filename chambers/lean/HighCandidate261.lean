import HighPair261
import HalfLocal261

/-! Finite and infinite returns with a given pivot. -/
open Set
noncomputable section
namespace Chambers.Chart.Pair
open Chambers.Affine Wheel

structure Candidate (f : Coeff) (p : Plane) (K : Set Plane) (S : Set Space) : Prop where
  web : AxisWeb f p K
  span : Span p K S
  witness : (∃ z T, ClosedOrbit f z T ∧ FourCycles.Surrounds (range (affine ∘ z)) p ∧ range z = S) ∨
    ∃ N : Network f, N.Pivot p ∧ N.support = S

def Blocked (f : Coeff) (p : Plane) := ∀ K S, ¬Candidate f p K S
def Free (f : Coeff) := f ∈ U ∧ NoOrbit f

variable {f : Coeff} {i : ℝ} {p : Plane} {K : Set Plane} {S : Set Space}

theorem nodal (h : 4*det f p ≤ tr f p^2) : Blocked f p := by
  intro K S he
  have ht := he.web.focus
  rw [Node.Focus,trace_jac,determinant_jac] at ht
  exact ht.not_ge h

theorem Candidate.same (h : Candidate f p K S) (hf : Rect f) (hk : 1 < f 3) (ha : f 6 ≠ 0) :
    ∀ q ∈ S, 0 < p.2*q.1.2 := by
  rcases h.witness with ⟨z,T,hz,hp,rfl⟩|⟨N,hN,rfl⟩
  · rintro _ ⟨t,rfl⟩;exact Gain.orbit_mark hf ha hz hp t
  exact fun _ hq => Gain.network_mark hN (Gain.sided hf ha hk) hq

theorem Candidate.side (h : Candidate f p K S) (hf : Rect f) (hk : 1 < f 3) (ha : f 6 ≠ 0)
    (hp : 0 < i*p.2) : ∀ q ∈ Star p K, 0 < i*q.2 := by
  have ht (q : Space) (hq : q ∈ S) : 0 < Wheel.side 0 i 0 q := by
    simpa [Wheel.side] using Gain.chain hp (h.same hf hk ha q hq)
  simpa [Wheel.side] using h.span.side_star ht (by simpa [Wheel.side] using hp)

theorem cert_block (h : Gain.Certificate f i) (hf : Rect f) (hk : 1 < f 3) (ha : f 6 ≠ 0)
    (hp : 0 < i*p.2) (hs : ∀ v, vel f v = 0 → 0 < i*v.2 → 0 ≤ det f v) : Blocked f p := by
  intro K S he
  rcases he.witness with ⟨z,T,hz,hm,_⟩|⟨N,hN,_⟩
  · exact h.return_no hf hk ha hz hm hp
  exact h.network hf hk ha hN hp hs

theorem high_free (hf : Form f) (hk : 1 < f 3) (ha : ¬badFinite f)
    (hp : ∀ p, vel f p = 0 → 0 ≤ det f p) (he : ∀ p, vel f p = 0 → Blocked f p) : Free f := by
  have hv : NoOrbit f := by
    intro z T hz
    obtain ⟨p,K,hw,hm,hs⟩ := orbit_span hz
    exact he p hw.zero K _ ⟨hw,hs,.inl ⟨z,T,hz,hm,rfl⟩⟩
  refine ⟨(regular_iff _).mpr ?_,hv⟩
  rintro (h|h|⟨z,T,hz,_⟩|h)
  · exact ha h
  · exact hf.infty.1 h
  · exact hv z T hz
  obtain ⟨N⟩ := network_of_circuit h
  obtain ⟨p,hp'⟩ := N.pivot_of_three hf.infty.1 (fun p h e => ha ⟨p,h,.inl e⟩) hf.infty.2
  have ht (q : Space) (hq : q ∈ N.knots) : q.2 = 0 := by
    have hv := N.isSaddle hq
    rcases hv.2.2 with hv'|hv'
    · exact (hv'.2.not_ge (hp _ (finite_zero hv'.1.ne' hv.2.1).2)).elim
    exact hv'.1
  obtain ⟨K,hw,hs⟩ := network_span hp' ht (Gain.away hf.1 hk)
  exact he p hw.zero K _ ⟨hw,hs,.inr ⟨N,hp',rfl⟩⟩

namespace Data
variable (a : Data)

theorem free (h : a.Good) (hl : Blocked a.F a.L) (hr : Blocked a.F a.R) : Free a.F := by
  refine high_free (a.valid h) h.k (a.affine h) (fun p hp => (a.branch h hp).1.le) ?_
  intro p hp
  rcases a.all h hp with rfl|rfl
  · exact hl
  exact hr

theorem upper_block (h : a.Good) (hc : Gain.Certificate a.F 1) : Blocked a.F a.L :=
  cert_block hc a.rectangular h.k (by rw [id6];norm_num) (by rw [one_mul];exact a.ytL h)
    (fun _ hp _ => (a.branch h hp).1.le)

end Data
end Chambers.Chart.Pair
