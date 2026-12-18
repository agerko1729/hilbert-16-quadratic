import RailSign261

/-! A comparison for a moving pair of saddles. Regular contact
with the residual line is excluded by transversality. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Wheel.Rail
open Chambers.Affine
variable {f g : Coeff} {K : Set Plane} {p q : Plane} {t : ℝ}
    (r : Rail g) (h : Guard g K)
    (hs : ∀ p ∈ rim K, vel g p = 0 → det g p < 0)
include r h hs

theorem positive (hp : p ∈ inner K) : 0 < r.L p := by
  by_cases he : p = 0
  · simpa [L,S,he] using r.width
  obtain ⟨s,hs',hr⟩ := h.point he
  have hb : 1 < s := lt_of_not_ge fun hb => hp s ⟨hs'.le,hb⟩ hr.1
  have he := r.nonneg h hs hr
  have hu : s*r.L p = r.L (s • p)+(s-1)*r.b := by simp [L,S]; ring
  have hv : 0 < s*r.L p := by
    rw [hu]; exact add_pos_of_nonneg_of_pos he (mul_pos (sub_pos.mpr hb) r.width)
  exact pos_of_mul_pos_right hv hs'.le

theorem contact (hp : p ∈ rim K) (he : r.L p = 0) : vel g p = 0 := by
  by_contra hm
  have hz : (vel g p).1 = 0 := by rw [r.field,show p.1+r.b-r.m*p.2 = 0 from he,mul_zero]
  have hv : (vel g p).2 ≠ 0 := fun hh => hm (Prod.ext hz hh)
  have hd : r.U p ≠ 0 := by
    unfold Rail.U; rw [hz,zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero r.skew hv)
  obtain ⟨q,hq,_,ht,_⟩ := r.improve (h.rim_through hp hm) univ_mem (-r.U p)
  exact ((ht (by rw [neg_mul]; exact neg_neg_of_pos (mul_self_pos.mpr hd))).trans_eq he).not_ge
    (r.nonneg h hs hq)

def Shift (f g : Coeff) (t : ℝ) := ∀ p : Plane, vel g p = vel f p + (0,t*p.2)

theorem part (ht : 0 ≤ t) (he : Shift f g t) : PartialTurn f g K := by
  intro p hp
  have hl : 0 ≤ r.L p := by
    rcases h.closure_cases hp with hp|hp
    · exact (r.positive h hs hp).le
    exact r.nonneg h hs hp
  have hu : vel f p = vel g p - (0,t*p.2) := eq_sub_of_add_eq (he p).symm
  have hv : wedge (vel g p) (vel f p) = t*r.c*p.2^2*r.L p := by
    rw [hu]; simp [wedge,r.field,L,S]; ring
  rw [hv]
  exact mul_nonneg (mul_nonneg (mul_nonneg ht r.scale.le) (sq_nonneg _)) hl

theorem untouched (ht : 0 < t) (he : Shift f g t)
    (hy : ∀ p : Plane, vel g p = 0 → p.2 = 0 → 0 ≤ det g p)
    (hp : p ∈ closure (inner K)) (hv : vel f p = 0) : p = 0 := by
  by_contra hne
  have hz : vel g p = (0,t*p.2) := by rw [he,hv,zero_add]
  have hm : vel g p ≠ 0 := by
    intro hh
    rcases h.closure_cases hp with hp|hp
    · exact spin_move (h.positive hp hne) hh
    have hx : t*p.2 = 0 := congrArg Prod.snd (hz.symm.trans hh)
    exact (hs _ hp hh).not_ge (hy _ hh ((mul_eq_zero.mp hx).resolve_left ht.ne'))
  have hx : p.2 ≠ 0 := by intro he; apply hm; simp [hz,he]
  have hg := congrArg Prod.fst hz
  rw [r.field] at hg
  have he : r.L p = 0 :=
    (mul_eq_zero.mp hg).resolve_left (mul_ne_zero (neg_ne_zero.mpr r.scale.ne') hx)
  rcases h.closure_cases hp with hp|hp
  · exact (r.positive h hs hp).ne' he
  exact hm (r.contact h hs hp he)

theorem excluded (ht : 0 < t) (he : Shift f g t)
    (hy : ∀ p : Plane, vel g p = 0 → p.2 = 0 → 0 ≤ det g p)
    (hf : Rotor f) (hd : 0 < det f 0) (hs' : 0 < tr f 0)
    (hu : f ∈ Chambers.U) (ho : NoOrbit f) (hfin : (zeros g).Finite) : False :=
  h.excluded_within hf hd hs' hu ho (r.part h hs ht.le he) hfin (fun _ => r.untouched h hs ht he hy)

end Chambers.Wheel.Rail
