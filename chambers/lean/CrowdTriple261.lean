import CrowdSinks261

/-! The remaining free coordinate is the distance of the
opposite reciprocal root to zero. At fixed excess of upper
separation and of shear per unit distance it lies in a single
open interval. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd.Three
abbrev P := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
def pool : Set P := Ioi 0 ×ˢ Ioi 0 ×ˢ Ioi 0 ×ˢ Ioi 0 ×ˢ Ioi 0 ×ˢ Ioo 0 1
def A (p : P) := p.1
def F (p : P) := A p+p.2.1
def E (p : P) := F p+p.2.2.1
def k (p : P) := p.2.2.2.1
def z (p : P) := p.2.2.2.2.1
def s (p : P) := p.2.2.2.2.2
def q (p : P) := A p/(F p+E p-A p+k p)
def u (p : P) := q p*(F p+E p)+z p
def rate (p : P) := q p*A p+u p
def cap (p : P) := min (z p/(1+q p)) (min (q p*A p*k p/u p)
  (4*(1-q p)*q p*A p*F p*E p/(rate p)^2))
def D (p : P) := s p*cap p
def data (p : P) : Binest.Data := ⟨q p,A p,F p,D p,-E p⟩
def arg (p : P) := D p*rate p
def form (p : P) := (data p).F (arg p)
variable {p : P} (h : p∈pool)
include h

theorem ordered : 0<A p ∧ A p<F p ∧ F p<E p ∧ 0<k p ∧ 0<z p ∧ s p∈Ioo 0 1 :=
  ⟨h.1,lt_add_of_pos_right _ h.2.1,lt_add_of_pos_right _ h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩

theorem bounds : 0<q p ∧ q p<1 ∧ 0<u p ∧ 0<rate p ∧ 0<cap p ∧ 0<D p ∧ D p<cap p := by
  obtain ⟨ha,hb,hc,hk,hz,hs⟩ := ordered h
  have hf := ha.trans hb
  have he := hf.trans hc
  have hp : A p<F p+E p-A p+k p := by linarith
  have hq : 0<q p := div_pos ha (ha.trans hp)
  have hq' : q p<1 := (div_lt_one (ha.trans hp)).mpr hp
  have hu : 0<u p := add_pos (mul_pos hq (add_pos hf he)) hz
  have hr : 0<rate p := add_pos (mul_pos hq ha) hu
  have hv : 0<cap p := by unfold cap;positivity
  exact ⟨hq,hq',hu,hr,hv,mul_pos hs.1 hv,by unfold D;nlinarith only [mul_lt_mul_of_pos_right hs.2 hv]⟩

theorem sinks : Sinks (data p) (arg p) := by
  obtain ⟨ha,hb,hc,hk,hz,hs⟩ := ordered h
  obtain ⟨hq,hq',hu,hr,hv,hd,ht⟩ := bounds h
  have he : q p*(F p+E p-A p+k p)=A p := div_mul_cancel₀ _ (by linarith only [ha,hb,hc,hk])
  rcases lt_min_iff.mp ht with ⟨h₁,ht⟩
  rcases lt_min_iff.mp ht with ⟨h₂,h₃⟩
  have l₁ := mul_lt_mul_of_pos_left ((lt_div_iff₀ (add_pos zero_lt_one hq)).mp h₁) hd
  have l₂ := (lt_div_iff₀ hu).mp h₂
  have l₃ := mul_lt_mul_of_pos_left ((lt_div_iff₀ (sq_pos_of_pos hr)).mp h₃) hd
  refine ⟨⟨hq,hq',ha,hd,hb,by simpa [data] using hc⟩,⟨hq,hq',?_,zero_lt_one⟩,?_,?_⟩
  · change (D p*rate p)^2+4*(1-q p)*(q p*A p*F p*D p*(-E p))<0
    linarith only [l₃]
  · rw [right_form]
    unfold arg rate u Binest.Data.P Binest.Data.D data;dsimp only
    linarith only [l₁]
  rw [left_form]
  unfold arg rate Binest.Data.P Binest.Data.D data;dsimp only
  linarith only [l₂,congrArg (fun x=>A p*x) he]

end Chambers.Fence.Crowd.Three
