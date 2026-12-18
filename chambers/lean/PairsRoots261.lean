import PairsTable261
import PairsBirth261

/-! Elementary rational interval checks for the degree-three slope equation. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Pairs
variable {p : Params} {a b c₀ x : ℝ}

theorem bracket (hab : a ≤ b) (hs : G p a * G p b < 0) :
    ∃ t ∈ Icc a b, G p t=0 := by
  have h : Continuous (G p) := by unfold G; fun_prop
  rcases mul_neg_iff.mp hs with h₁|h₁
  · exact intermediate_value_Icc' hab h.continuousOn ⟨h₁.2.le,h₁.1.le⟩
  exact intermediate_value_Icc hab h.continuousOn ⟨h₁.1.le,h₁.2.le⟩

def e (p : Params) (a : ℝ) := u p*a+d p+2*n p
def j (p : Params) (a : ℝ) := e p a*a+1+u p+c p
def rem (p : Params) (a t : ℝ) := u p*t^2+e p a*t+j p a

theorem remainder (ha : G p a = 0) (hx : G p x = 0) (hne : x ≠ a) :
    rem p a x=0 := by
  have he : (x-a)*rem p a x=0 := by
    unfold rem j e
    unfold G at ha hx
    linear_combination hx-ha
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne)

theorem single (ha : G p a = 0) (ht : (e p a)^2 < 4*u p*j p a) (hx : G p x = 0) : x=a := by
  by_contra hn
  have h := remainder ha hx hn
  have hh : (2*u p*x+e p a)^2 = (e p a)^2-4*u p*j p a := by
    unfold rem at h; linear_combination 4*u p*h
  linarith [sq_nonneg (2*u p*x+e p a)]

theorem three (hu : u p ≠ 0) (ha : G p a=0) (hb : G p b=0) (hc : G p c₀=0)
    (h₁ : a < b) (h₂ : b < c₀) (hx : G p x=0) : x=a ∨ x=b ∨ x=c₀ := by
  by_cases he : x=a
  · exact .inl he
  right
  have h₃ := remainder ha hb h₁.ne'
  have h₄ := remainder ha hc (h₁.trans h₂).ne'
  have h₅ := remainder ha hx he
  unfold rem at h₃ h₄ h₅
  have he' : (b-c₀)*(u p*(b+c₀)+e p a)=0 := by linear_combination h₃-h₄
  have he'' := (mul_eq_zero.mp he').resolve_left (sub_ne_zero.mpr h₂.ne)
  have ht : u p*((x-b)*(x-c₀))=0 := by linear_combination h₅-h₃-(x-b)*he''
  simpa only [mul_eq_zero,sub_eq_zero] using (mul_eq_zero.mp ht).resolve_left hu

theorem powers_pos (ht : x ∈ Icc a b) (ha : 0 ≤ a) :
    a ≤ x ∧ x ≤ b ∧ a^2 ≤ x^2 ∧ x^2 ≤ b^2 ∧ a^3 ≤ x^3 ∧ x^3 ≤ b^3 ∧
    a^4 ≤ x^4 ∧ x^4 ≤ b^4 := by
  have hh (n : ℕ) : a^n ≤ x^n ∧ x^n ≤ b^n :=
    ⟨pow_le_pow_left₀ ha ht.1 n,pow_le_pow_left₀ (ha.trans ht.1) ht.2 n⟩
  exact ⟨ht.1,ht.2,(hh 2).1,(hh 2).2,(hh 3).1,(hh 3).2,hh 4⟩

theorem powers_neg (ht : x ∈ Icc a b) (hb : b ≤ 0) :
    a ≤ x ∧ x ≤ b ∧ b^2 ≤ x^2 ∧ x^2 ≤ a^2 ∧ a^3 ≤ x^3 ∧ x^3 ≤ b^3 ∧
    b^4 ≤ x^4 ∧ x^4 ≤ a^4 := by
  have hz := powers_pos (show -x ∈ Icc (-b) (-a) from ⟨neg_le_neg ht.2,neg_le_neg ht.1⟩)
    (neg_nonneg.mpr hb)
  obtain ⟨_,_,h₂,h₂',h₃,h₃',h₄,h₄'⟩ := hz
  ring_nf at h₂ h₂' h₃ h₃' h₄ h₄'
  exact ⟨ht.1,ht.2,h₂,h₂',by linarith,by linarith,h₄,h₄'⟩

end Chambers.Pairs
