import GlideImage261

/-! A framed radial sweep in the correct closed half-plane,
including all directions with no affine cut. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel.Rail
open Chambers.Affine
variable {f g : Coeff} {K : Set Plane} {p q : Plane} {t : ℝ} (r : Rail g)

structure Side (K : Set Plane) : Prop extends Sweep g K where
  ok : ∀ p ∈ K, 0 ≤ r.L p
  far : ∀ v ≠ 0, ¬ reaches K v → 0 ≤ v.1-r.m*v.2

theorem side_frame {N : Network f} {M : Matrix2} {u : Plane} (h : N.Pivot p)
    (hp : Pushes M u f g) (ho : act M p+u=0) (hs : 0 < determinant M*Network.sense f p)
    (hi : LeadingRegular g) : ∃ K, r.Side K := by
  obtain ⟨K,hK⟩ := framed h hp ho hs
  have ht (q : Space) (hq : q ∈ extFrame M u '' N.support) : 0 ≤ r.H q := by
    obtain ⟨q,hq,rfl⟩ := hq
    exact r.correct_side (trace_frame h hp ho hs) hi hK.toRotor hq
  refine ⟨K,hK.toSweep,?_,?_⟩
  · intro v hv
    obtain ⟨q,hq,hw,rfl⟩ := hK.witness _ hv
    have hh := ht _ hq
    rw [r.affH hw.ne'] at hh
    exact nonneg_of_mul_nonneg_right hh hw
  intro v hv hn
  obtain ⟨t,ht',hq⟩ := hK.escape _ hv hn
  have hh := ht _ hq
  apply nonneg_of_mul_nonneg_right _ ht'
  simp [H] at hh
  linarith only [hh]

namespace Side
variable {r} (h : r.Side K)
include h

theorem inside (hp : p ∈ inner K) : 0 < r.L p := by
  by_cases he : p = 0
  · simpa [L,S,he] using r.width
  by_cases hn : reaches K p
  swap
  · have hh := h.far _ he hn
    unfold L S; linarith only [hh,r.width]
  obtain ⟨s,hs',hr⟩ := hn
  have hb : 1 < s := lt_of_not_ge fun hb => hp s ⟨hs'.le,hb⟩ hr
  have he := h.ok _ hr
  have hu : s*r.L p = r.L (s • p)+(s-1)*r.b := by simp [L,S]; ring
  have hv : 0 < s*r.L p := by
    rw [hu]; exact add_pos_of_nonneg_of_pos he (mul_pos (sub_pos.mpr hb) r.width)
  exact pos_of_mul_pos_right hv hs'.le

theorem saddle (hp : p ∈ rim K) (hv : vel g p = 0) : det g p < 0 :=
  ((h.turns _ hp.1).resolve_left fun hh => spin_move hh hv).2

theorem contact (hp : p ∈ rim K) (he : r.L p = 0) : vel g p = 0 := by
  by_contra hm
  have hz : (vel g p).1 = 0 := by rw [r.field,show p.1+r.b-r.m*p.2 = 0 from he,mul_zero]
  have hv : (vel g p).2 ≠ 0 := fun hh => hm (Prod.ext hz hh)
  have hd : r.U p ≠ 0 := by
    unfold Rail.U; rw [hz,zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero r.skew hv)
  obtain ⟨q,hq,_,ht,_⟩ := r.improve (h.through p hp.1 hm) univ_mem (-r.U p)
  exact ((ht (by rw [neg_mul]; exact neg_neg_of_pos (mul_self_pos.mpr hd))).trans_eq he).not_ge
    (h.ok q hq)

theorem untouched (ht : 0 < t) (he : Shift f g t)
    (hy : ∀ p : Plane, vel g p = 0 → p.2 = 0 → 0 ≤ det g p)
    (hp : p ∈ closure (inner K)) (hv : vel f p = 0) : p = 0 := by
  by_contra hne
  have hz : vel g p = (0,t*p.2) := by rw [he,hv,zero_add]
  have hm : vel g p ≠ 0 := by
    intro hh
    rcases h.toSweep.closure_cases hp with hp|hp
    · exact spin_move (h.toSweep.positive hp hne) hh
    have hx : t*p.2 = 0 := congrArg Prod.snd (hz.symm.trans hh)
    exact (h.saddle hp hh).not_ge (hy _ hh ((mul_eq_zero.mp hx).resolve_left ht.ne'))
  have hx : p.2 ≠ 0 := by intro he; apply hm; simp [hz,he]
  have hg := congrArg Prod.fst hz
  rw [r.field] at hg
  have he : r.L p = 0 :=
    (mul_eq_zero.mp hg).resolve_left (mul_ne_zero (neg_ne_zero.mpr r.scale.ne') hx)
  rcases h.toSweep.closure_cases hp with hp|hp
  · exact (h.inside hp).ne' he
  exact hm (h.contact hp he)

end Side
end Chambers.Wheel.Rail