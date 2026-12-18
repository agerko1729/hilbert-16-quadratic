import PairsModel261
import DivisorGauge261

/-! Certificates for all affine equilibria in the oscillator chart.
Non-saddle entries must either be nodes or carry an exclusion
certificate at the second focus. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Pairs
open Chambers.Affine
variable {p : Params} {r : ℝ} {S A B : Set ℝ}

def W (p : Params) (r : ℝ) := (1+r^2)*(T p r)^2-4*H p r*grad p r
def safe (p : Params) (r : ℝ) := 0 ≤ W p r ∨ Nonempty (Divisor.Test (F p) (pt p r))

def sad (p : Params) (r : ℝ) := G p r = 0 ∧ H p r*grad p r < 0
def pos (p : Params) (r : ℝ) := G p r = 0 ∧ 0 < H p r*grad p r ∧ 0 < H p r*T p r ∧ safe p r
def neg (p : Params) (r : ℝ) := G p r = 0 ∧ 0 < H p r*grad p r ∧ H p r*T p r < 0 ∧ safe p r

private theorem mult {z : ℝ} (he : H p r ≠ 0) :
    Y p r*z = ((1+r^2)/H p r^2)*(H p r*z) := by
  unfold Y
  field_simp

theorem sad.spec (hs : sad p r) : H p r ≠ 0 ∧ pt p r ∈ Zeros.saddles (F p) := by
  have he := left_ne_zero_of_mul hs.2.ne
  obtain ⟨hz,hd,_⟩ := root hs.1 he
  refine ⟨he,hz,?_⟩
  rw [hd,mult he]
  exact mul_neg_of_pos_of_neg (by positivity) hs.2

theorem pos.spec (hs : pos p r) : H p r ≠ 0 ∧ pt p r ∈ Zeros.sources (F p) := by
  have he := left_ne_zero_of_mul hs.2.1.ne'
  obtain ⟨hz,hd,ht⟩ := root hs.1 he
  refine ⟨he,hz,?_,?_⟩
  · rw [hd,mult he]; exact mul_pos (by positivity) hs.2.1
  rw [ht,mult he]; exact mul_pos (by positivity) hs.2.2.1

theorem neg.spec (hs : neg p r) : H p r ≠ 0 ∧ pt p r ∈ Zeros.sinks (F p) := by
  have he := left_ne_zero_of_mul hs.2.1.ne'
  obtain ⟨hz,hd,ht⟩ := root hs.1 he
  refine ⟨he,hz,?_,?_⟩
  · rw [hd,mult he]; exact mul_pos (by positivity) hs.2.1
  rw [ht,mult he]; exact mul_neg_of_pos_of_neg (by positivity) hs.2.2.1

theorem safe.test (hs : safe p r) (he : H p r ≠ 0) (hg : G p r=0)
    (ht : tr (F p) (pt p r)^2 < 4*det (F p) (pt p r)) :
    Nonempty (Divisor.Test (F p) (pt p r)) := by
  rcases hs with hs|hs
  swap; exact hs
  obtain ⟨_,hd,htr⟩ := root hg he
  rw [hd,htr] at ht
  have ha : (Y p r*T p r)^2-4*(Y p r*grad p r) = ((1+r^2)/H p r^2)*W p r := by
    unfold W Y
    field_simp
  exact ((sub_neg.mpr ht).not_ge (ha.symm ▸ mul_nonneg (by positivity) hs)).elim

structure Table (p : Params) (S A B : Set ℝ) : Prop where
  exhaust : ∀ r, G p r = 0 → r ∈ S ∨ r ∈ A ∨ r ∈ B
  saddle : ∀ r ∈ S, sad p r
  source : ∀ r ∈ A, pos p r
  sink : ∀ r ∈ B, neg p r

namespace Table
variable (t : Table p S A B)
include t

theorem simple : SimpleZeros (F p) := by
  intro x hx
  rcases solve hx with rfl | ⟨r,hg,_,rfl⟩
  · rw [(origin p).2.2.1]; exact one_ne_zero
  rcases t.exhaust r hg with hs|hs|hs
  · exact (t.saddle r hs).spec.2.2.ne
  · exact (t.source r hs).spec.2.2.1.ne'
  · exact (t.sink r hs).spec.2.2.1.ne'

theorem controls (h₀ : Nonempty (Divisor.Test (F p) 0)) : Divisor.controls (F p) := by
  intro x hx hf
  rcases solve hx with rfl | ⟨r,hg,he,rfl⟩
  · exact h₀
  rcases t.exhaust r hg with hs|hs|hs
  · have ha := (t.saddle r hs).spec.2.2
    nlinarith only [hf,ha,sq_nonneg (tr (F p) (pt p r))]
  · exact (t.source r hs).2.2.2.test he hg hf
  · exact (t.sink r hs).2.2.2.test he hg hf

theorem clean (hi : ¬badInfinity (F p)) (h₀ : Nonempty (Divisor.Test (F p) 0))
    (C : Divisor.Gauge (F p)) (hb : ∀ N : Network (F p), N.Interior) :
    Hopf.Clean (F p) 0 := by
  obtain ⟨hz,ht,hd,_⟩ := origin p
  have h := t.controls h₀
  refine ⟨hz,by rw [hd]; norm_num,ht,t.simple,hi,Divisor.no_circuit h hi t.simple C.unique hb,
    ?_,fun _ ha _ hs => C.only ha hs⟩
  exact fun _ _ hc => Divisor.no_orbit h (Zeros.finite (leading_of_good_infinity hi) t.simple) hc

theorem saddles : (Zeros.saddles (F p)).ncard = S.ncard := by
  symm; apply Set.BijOn.ncard_eq (f:=pt p)
  refine ⟨fun _ h => (t.saddle _ h).spec.2,fun _ h _ _ he => pt_inj (t.saddle _ h).spec.1 he,?_⟩
  rintro x ⟨hx,hd⟩
  rcases solve hx with rfl | ⟨r,hg,_,rfl⟩
  · rw [(origin p).2.2.1] at hd; linarith
  rcases t.exhaust r hg with hs|hs|hs
  · exact ⟨r,hs,rfl⟩
  · exact (hd.not_ge (t.source _ hs).spec.2.2.1.le).elim
  · exact (hd.not_ge (t.sink _ hs).spec.2.2.1.le).elim

theorem sources : (Zeros.sources (F p)).ncard = A.ncard := by
  symm; apply Set.BijOn.ncard_eq (f:=pt p)
  refine ⟨fun _ h => (t.source _ h).spec.2,fun _ h _ _ he => pt_inj (t.source _ h).spec.1 he,?_⟩
  rintro x ⟨hx,hd,ht⟩
  rcases solve hx with rfl | ⟨r,hg,_,rfl⟩
  · rw [(origin p).2.1] at ht; exact (lt_irrefl _ ht).elim
  rcases t.exhaust r hg with hs|hs|hs
  · exact (hd.not_ge (t.saddle _ hs).spec.2.2.le).elim
  · exact ⟨r,hs,rfl⟩
  · exact (ht.not_ge (t.sink _ hs).spec.2.2.2.le).elim

theorem sinks : (Zeros.sinks (F p)).ncard = B.ncard := by
  symm; apply Set.BijOn.ncard_eq (f:=pt p)
  refine ⟨fun _ h => (t.sink _ h).spec.2,fun _ h _ _ he => pt_inj (t.sink _ h).spec.1 he,?_⟩
  rintro x ⟨hx,hd,ht⟩
  rcases solve hx with rfl | ⟨r,hg,_,rfl⟩
  · rw [(origin p).2.1] at ht; exact (lt_irrefl _ ht).elim
  rcases t.exhaust r hg with hs|hs|hs
  · exact (hd.not_ge (t.saddle _ hs).spec.2.2.le).elim
  · exact (ht.not_ge (t.source _ hs).spec.2.2.2.le).elim
  · exact ⟨r,hs,rfl⟩

theorem lifted : Hopf.lifted (F p) = (angularTag (F p),S.ncard,A.ncard+1,B.ncard) := by
  rw [Hopf.lifted,t.saddles,t.sources,t.sinks]
end Table
end Chambers.Pairs
