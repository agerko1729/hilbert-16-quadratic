import SecRecover261

/-! In a one-direction degree-zero family both endpoints
at infinity are nonsaddles. The finite saddle alone
determines the criterion on diverging periods. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Node.Elliptic
open Chambers.Affine
variable {f : Coeff}
theorem Sole.companion (h : Sole f) (hf : ¬badInfinity f) (hdeg : leadingTag f=0) :
    ∃ p : Plane, p≠0 ∧ vel f p=0 ∧ ∀ q : Plane, vel f q=0 → q=0 ∨ q=p := by
  have hl := leading_of_good_infinity hf
  have hs : (Zeros.saddles f).Finite :=
    (Zeros.finite hl h.simple).subset (fun _ hh => hh.1)
  have he : zeros f = insert 0 (Zeros.saddles f) := by
    ext z
    change vel f z=0 ↔ z=0 ∨ vel f z=0 ∧ det f z <0
    constructor
    · intro hz
      by_cases hn : z=0
      · exact .inl hn
      exact .inr ⟨hz,h.2.2 z hz hn⟩
    rintro (rfl|hp)
    · exact h.1
    exact hp.1
  have hp : 0 ∉ Zeros.saddles f := fun hd => hd.2.not_gt h.2.1
  have hi := (Zeros.index_sum hl h.simple).2
  rw [he,ncard_insert_of_notMem hp hs,hdeg] at hi
  have hs : (Zeros.saddles f).ncard=1 := by omega
  obtain ⟨p,hp'⟩ := ncard_eq_one.mp hs
  have hn : p ≠ 0 := by rintro rfl;exact hp (hp'.symm ▸ mem_singleton 0)
  rw [hp'] at he
  exact ⟨p,hn,he.symm.subset (.inr rfl),fun _ hq => he.subset hq⟩

theorem no_poles (hi : ¬badInfinity f) (hl : leadingTag f=0) (ha : angularTag f=1)
    (p : Plane) : ¬saddle f (p,0) := by
  intro he
  obtain ⟨_,hp,hp',hrise⟩ := Equator.data he
  obtain ⟨q,hq,hq'⟩ := (Equator.single hi (by rw [hl];norm_num) hp hp' hrise).1
  have hn : q≠0 := by rintro rfl;simp [wedge] at hq
  have hc : (dirs f).encard ≤ 1 := by rw [count_dirs ((infinity_regular_iff _).mp hi).2,ha];norm_num
  obtain ⟨u,t,ht,rfl⟩ := Limit.has_rep p hp
  obtain ⟨v,r,hr,rfl⟩ := Limit.has_rep q hn
  rw [Limit.ang_scale] at hp' hq'
  have hu : u ∈ dirs f := (mul_eq_zero.mp hp').resolve_left (pow_ne_zero _ ht)
  have hv : v ∈ dirs f := (mul_eq_zero.mp hq').resolve_left (pow_ne_zero _ hr)
  rw [encard_le_one_iff_subsingleton.mp hc hv hu] at hq
  apply hq;simp [wedge];ring

end Chambers.Node.Elliptic

namespace Chambers.SecPair.Route
open Node.Elliptic Wheel
variable {L : Route} {t : ℝ} {p : Plane}

theorem knots (ht : t∈L.interval) (hp : vel (L.F t) p=0) : p=0 ∨ p=peg 1 := by
  obtain ⟨q,_,_,hq⟩ := (L.sole _ ht).companion (L.good _ ht) (L.lead _ ht)
  have he := (hq _ (L.saddle _ ht)).resolve_left (by simp [peg])
  rw [he];exact hq _ hp

theorem expanding (ht : t∈L.interval) (hs : 0<tr (L.F t) (peg 1)) :
    Limit.ExpandingSaddles (L.F t) := by
  intro z hz
  rcases hz.1.2.eq_or_lt with he|hw
  · have he : z=(z.1,0) := Prod.ext rfl he.symm
    rw [he] at hz
    exact (no_poles (L.good _ ht) (L.lead _ ht) (L.one _ ht) _ hz).elim
  have he := finite_zero hw.ne' hz.2.1
  have hh : 0<tr (L.F t) (affine z) := by
    rcases knots ht he.2 with h|h
    · rw [h];exact L.trace _ ht
    rwa [h]
  have hv : radial (L.F t) z=0 := by
    have hx := congrArg Prod.snd hz.2.1
    exact neg_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hw.ne')
  rw [Return.divS_affine _ hw.ne',hv,mul_zero,sub_zero]
  exact mul_pos hw hh

end Chambers.SecPair.Route
