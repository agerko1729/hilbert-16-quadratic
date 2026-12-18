import DuetGood261

open Set
noncomputable section
namespace Chambers.Duet
open Chambers.Affine
variable {f : Coeff}

def row (f : Coeff) : Row :=
  let k := f 11/f 10
  let m := f 8/f 10
  ⟨f 0,f 10,m,k,f 4,f 5,f 2-(2*f 0*k+f 4)*m⟩

theorem Pair.bounds (h : Pair f L R) (hz : f 6 = 0) :
    0 < f 0 ∧ f 10 < 0 ∧ f 10 < f 8 ∧ f 8 < -f 10 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.coeffs
  have ha := h.source.2.1
  have hb := h.source.2.2
  have hc := h.sink.2.1
  simp [L,R,det,tr,h₁,h₂,h₃,h₄,hz] at ha hb hc
  have hPlus : 0 < 2*f 0*(f 8-f 10) := by linarith only [ha]
  have hMinus : 0 < 2*f 0*(-f 8-f 10) := by linarith only [hc]
  rcases mul_pos_iff.mp hPlus with ht|ht
  swap; linarith only [ht.1,ht.2,hb]
  have hh := pos_of_mul_pos_right hMinus ht.1.le
  exact ⟨by linarith only [ht.1],by linarith only [ht.2,hh],by linarith only [ht.2],by linarith only [hh]⟩

theorem Pair.form (h : Pair f L R) (hz : f 6 = 0) : (row f).form = f := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.coeffs
  have hn := (h.bounds hz).2.1.ne
  funext i
  fin_cases i <;> simp [Row.form,Row.shiftY,row,h₁,h₂,h₃,h₄,hz,mul_div_cancel₀ _ hn]

theorem Pair.good (h : Pair f L R) (hu : f ∈ U) (ha : angularTag f = 1) (hz : f 6 = 0) :
    Row.Good (row f) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.bounds hz
  have he := h.form hz
  have hi : ¬badInfinity f := fun he => no_event hu (.inr (.inl he))
  have hd : delta f < 0 := by
    rcases lt_or_gt_of_ne ((infinity_regular_iff f).mp hi).2 with hd|hd
    · exact hd
    have h' : angularTag f = 3 := ite_eq_left hd
    omega
  rw [←he,Row.angular] at hd
  have hw : Row.Shape (row f) := ⟨h₁,h₂,(lt_div_iff_of_neg h₂).mpr (by linarith only [h₄]),
    (div_lt_iff_of_neg h₂).mpr (by simpa using h₃),neg_of_mul_neg_right hd (sq_nonneg _)⟩
  exact hw.good (by rwa [he])

theorem reaches (hu : f ∈ U) (hn : Wheel.NoOrbit f) (ha : angularTag f = 1)
    (hs : (Zeros.sources f).ncard = 1) (ht : (Zeros.sinks f).ncard = 1) :
    ∃ w : Row, w.Good ∧ JoinedIn U f w.form := by
  obtain ⟨p,q,h⟩ := find hu hs ht
  obtain ⟨g,hj,hg,hz,ha'⟩ := h.reduce hu hn ha
  exact ⟨row g,hg.good hj.target_mem ha' hz,by rwa [hg.form hz]⟩

end Chambers.Duet
