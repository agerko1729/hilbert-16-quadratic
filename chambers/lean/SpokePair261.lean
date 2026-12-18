import DuplexUsable261
import SecSeparate261

/-! A pair of periodic images at a strong equilibrium excludes even
a zero trace or a nonisolated periodic orbit at the other equilibrium. -/
open Set
noncomputable section
namespace Chambers.Spoke
open Chambers.Affine Tests
open FourCycles (Surrounds)
variable {f : Coeff} {m n : Plane}
def Pair (f : Coeff) (m : Plane) :=
  ∃G H,(field f).PeriodicOrbit G ∧ Surrounds G m ∧
    (field f).PeriodicOrbit H ∧ Surrounds H m ∧ G≠H

theorem Pair.forced (h : Pair f m) : Robust f m := by
  obtain ⟨G,H,hg,hs,hh,ht,hne⟩ := h
  intro R _ _ hv
  exact (hne ((hv _ hg hs).symm.trans (hv _ hh ht))).elim

theorem Pair.crowded (h : Pair f m) (hz : vel f m=0) (hc : Clean (field f) m) :
    ¬Narrow (field f) m := by
  obtain ⟨G,H,hg,hs,hh,ht,hne⟩ := h
  intro hn
  exact hne (hn (hc.belongs ((field_eval f m).trans hz) hg hs) (hc.belongs ((field_eval f m).trans hz) hh ht))

theorem Pair.same (h : Pair f m) (hz : vel f m=0) (hd : 0<det f m) (ht : tr f m≠0)
    (hi : ¬badInfinity f) (hl : leadingTag f=0) (hn : At f n) : m=n := by
  by_contra he
  have h' := h
  obtain ⟨G,H,hg,hs,_⟩ := h'
  have hm : At f m := ⟨hz,hd,.inr ⟨G,hg,hs⟩⟩
  obtain ⟨M,u,p,_,hp,hv⟩ := Duplex.display hm hn he hi hl (.inl ht)
  obtain ⟨s,hs⟩ : ∃s,Signed (field p.make) (act M m+u) s := by
    rcases hv with hv|hv
    · exact ⟨_,hv.signed.1⟩
    exact ⟨_,hv.signed.2⟩
  have he : Clean (field p.make) (act M m+u) := by
    intro G hS P r hR
    exact sub_ne_zero.mp (right_ne_zero_of_mul ((hs.2 _ hR.1 hS).2 _ _ hR).ne)
  exact h.crowded hz (Clean.unpush hp he) (Narrow.unpush hp hs.1)

theorem Pair.covers (h : Pair f m) (hz : vel f m=0) (hd : 0<det f m) (ht : tr f m≠0)
    (hi : ¬badInfinity f) (hl : leadingTag f=0) {G : Set Plane} (hg : (field f).PeriodicOrbit G) :
    Surrounds G m := by
  obtain ⟨q,⟨he,hq⟩,hs,_⟩ := FourCycles.periodic_orbit_mark hg
  rw [field_eval] at he
  rw [field_trace,field_det] at hq
  rw [h.same hz hd ht hi hl ⟨he,by linarith only [hq,sq_nonneg (tr f q)],.inr ⟨G,hg,hs⟩⟩]
  exact hs
end Chambers.Spoke