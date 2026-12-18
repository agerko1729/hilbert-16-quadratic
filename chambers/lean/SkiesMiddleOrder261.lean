import SkiesMiddleTransfer261

/-! In the negative-tilt saddle chart the nonextreme
mark is the last of the three positive ordinates. -/
open Set Function
noncomputable section
namespace Chambers.Skies.Median.Pole
open Chambers.Affine Chart Wheel Trine
variable {w : Data} (p : Pole w)
def X (u : ℝ) := (p.map (-u,1/u)).1
def Y (u : ℝ) := (p.map (-u,1/u)).2
theorem diffX {r s : ℝ} (hr : r≠0) (hs : s≠0) :
    (p.X r-p.X s)*(r*s)=(s-r)*(w.k*r*s+p.j) := by
  simp [X,map,M,off,act];field_simp;ring
theorem diffY {r s : ℝ} (hr : r≠0) (hs : s≠0) :
    (p.Y r-p.Y s)*(r*s)=p.σ*(s-r)*(p.z-r*s) := by
  simp [Y,map,M,off,act];field_simp;ring

variable (h : w.Roots)
include h
theorem saddle_zero : vel w.f w.s=0 := by
  rw [h.move,h.splitS,w.seat];simp [Data.driftQ,h.posB.ne']
theorem equal {x : Plane} (he : vel w.f x=0) : (p.map x).1*(p.map x).2= -p.g := by
  have ht := p.normal h x
  rw [he] at ht;simp [pull] at ht;linarith only [ht]
theorem equal_all :
    p.X w.C*p.Y w.C= -p.g ∧ p.X w.B*p.Y w.B= -p.g ∧ p.X w.A*p.Y w.A= -p.g ∧ p.X (-w.v)*p.Y (-w.v)= -p.g := by
  have h₁ := p.equal h h.zn.2.1
  have h₂ := p.equal h (saddle_zero h)
  have h₃ := p.equal h h.zn.1
  have h₄ := p.equal h h.zn.2.2
  rw [w.zenith] at h₁
  rw [w.seat] at h₂
  rw [w.pole] at h₃
  rw [w.mark] at h₄
  exact ⟨h₁,h₂,h₃,by simpa [X,Y,neg_div] using h₄⟩
theorem rises (ho : p.σ=1) (hd : (hi w).δ<0) {r s : ℝ}
    (hr : 0<r) (hrs : r<s) (hb : r≤w.B) (ha : s≤w.A) :
    p.X s<p.X r ∧ p.Y s<p.Y r := by
  have hs := hr.trans hrs
  have hp := p.join h
  rw [ho,one_mul] at hp
  have hh : r*s<p.z := by rw [mul_comm];exact (mul_le_mul ha hb hr.le h.posA.le).trans_lt (p.beyond h hd ho)
  constructor <;> apply sub_pos.mp <;> apply pos_of_mul_pos_left _ (mul_pos hr hs).le
  · rw [p.diffX hr.ne' hs.ne'];exact mul_pos (sub_pos.mpr hrs) (add_pos (mul_pos (mul_pos h.posK hr) hs) hp)
  rw [p.diffY hr.ne' hs.ne',ho,one_mul];exact mul_pos (sub_pos.mpr hrs) (sub_pos.mpr hh)
theorem east_side (ho : p.σ=1) (hd : (hi w).δ<0) :
    p.X w.C<p.X (-w.v) ∧ p.Y (-w.v)<p.Y w.A := by
  have hp := p.join h
  rw [ho,one_mul] at hp
  have he := p.beyond h hd ho
  have hj : p.j<w.k*w.v*w.C := by
    apply lt_of_mul_lt_mul_right _ (mul_pos h.posA h.posB).le
    have hv := mul_lt_mul_of_pos_left he hp
    rw [p.prod] at hv;unfold area at hv;linarith only [hv]
  have ht := neg_neg_of_pos h.v
  constructor
  · apply sub_pos.mp
    apply pos_of_mul_neg_left _ (mul_neg_of_neg_of_pos ht h.hC).le
    rw [p.diffX ht.ne h.hC.ne']
    exact mul_neg_of_pos_of_neg (sub_pos.mpr (ht.trans h.hC)) (by linarith only [hj])
  apply sub_neg.mp
  apply neg_of_mul_pos_left _ (mul_neg_of_neg_of_pos ht h.posA).le
  rw [p.diffY ht.ne h.posA.ne',ho,one_mul]
  exact mul_pos (sub_pos.mpr (ht.trans h.posA)) (sub_pos.mpr
    ((mul_neg_of_neg_of_pos ht h.posA).trans ((mul_pos h.posA h.posB).trans he)))
theorem ordered (ho : p.σ=1) (hd : (hi w).δ<0) :
    0<p.g ∧ 0<p.Y w.A ∧ p.Y w.A<p.Y w.B ∧ p.Y w.B<p.Y w.C ∧ p.Y (-w.v)<0 := by
  obtain ⟨hx,hy⟩ := p.rises h ho hd h.hC h.hB h.hB.le h.hA.le
  obtain ⟨hu,hv⟩ := p.rises h ho hd h.posB h.hA le_rfl le_rfl
  obtain ⟨ht,hs⟩ := p.east_side h ho hd
  obtain ⟨h₁,h₂,h₃,h₄⟩ := p.equal_all h
  have hC : 0<p.Y w.C := by
    by_contra! hn
    have hb : 0<p.X w.C := by
      apply pos_of_mul_pos_left _ (sub_pos.mpr hy).le
      linarith only [h₁,h₂,mul_neg_of_pos_of_neg (sub_pos.mpr hx) (hy.trans_le hn)]
    linarith only [h₁,h₄,mul_neg_of_pos_of_neg (hb.trans ht) (sub_neg.mpr ((hs.trans hv).trans hy)),
      mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr ht).le hn]
  have hB : p.X w.B<0 := by
    apply neg_of_mul_neg_left _ (sub_pos.mpr hy).le
    linarith only [h₁,h₂,mul_pos (sub_pos.mpr hx) hC]
  have hA : 0<p.Y w.A := by
    apply pos_of_mul_pos_right _ (sub_pos.mpr hu).le
    linarith only [h₂,h₃,mul_neg_of_neg_of_pos hB (sub_pos.mpr hv)]
  have hg : 0<p.g := neg_lt_zero.mp (h₃ ▸ mul_neg_of_neg_of_pos (hu.trans hB) hA)
  refine ⟨hg,hA,hv,hy,?_⟩
  have hh : 0<p.X (-w.v) := by
    apply pos_of_mul_pos_left _ (sub_pos.mpr ((hs.trans hv).trans hy)).le
    linarith only [h₁,h₄,mul_pos (sub_pos.mpr ht) hC]
  exact neg_of_mul_neg_right (h₄.symm ▸ neg_neg_of_pos hg) hh.le
end Chambers.Skies.Median.Pole