import SecSlopePair261

/-! Coordinates k=−x/r on the transverse wall. The
quadratic pair at r=0 has a strictly positive radial
gap even though both traces there vanish. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecPair.Face
open Base
variable {k u r v : ℝ} {P : Base}
def D (k u : ℝ) := 3*u+1-k
def V (k u r : ℝ) := (k-1+u^2-k*u*r^2)/D k u
def G (k u r : ℝ) : Base := ((-k*r,u),(r,V k u r))
def A (k u r : ℝ) := V k u r+1-u+k*r^2

theorem v_eq (hd : D k u≠0) (r : ℝ) : D k u*V k u r=k-1+u^2-k*u*r^2 := by
  rw [V,mul_div_cancel₀ _ hd]

theorem a_eq (hd : D k u≠0) (r : ℝ) :
    D k u*A k u r=u*(k+2-2*u)+k*(2*u+1-k)*r^2 := by
  have hv := v_eq hd r
  unfold A D at *
  linear_combination hv

theorem zero (hd : D k u≠0) (r : ℝ) : (G k u r).first=0 := by
  have hv := v_eq hd r
  unfold D at hv
  unfold first G Base.x Base.u Base.v Base.r SecWeak.E
  linear_combination r*hv

theorem radial (k u r : ℝ) : (G k u r).a=A k u r := by unfold Base.a G Base.x Base.u Base.v Base.r SecWeak.A A;ring
theorem mixed (k u r : ℝ) : (G k u r).h=(1-k-u)*r := by unfold Base.h G Base.x Base.u Base.r SecWeak.H;ring
theorem trace (k u r : ℝ) : (G k u r).d=(1-k)*r := by unfold Base.d G Base.x Base.r;ring

structure Inside (k u : ℝ) : Prop where
  kpos : 0<k
  upos : 0<u
  det : 0<D k u
  a : 2*u<k+2
  v : 1<k+u^2

private theorem quadratic_bound (hk : 0≤k) (hu : k+2≤2*u) :
    4*k*(2*u+1-k)*(k-1+u^2) ≤ (D k u)^2*(1-k-u)^2 := by
  let j := 2*u-k-2
  have hj : 0≤j := by unfold j;linarith only [hu]
  rw [←sub_nonneg,show u=(2+k+j)/2 by unfold j;ring]
  unfold D
  ring_nf
  positivity

theorem inside (hk : 0<k) (hd : 0<D k u) (hw : (G k u r).Valid) : Inside k u := by
  have hu : 0<u := hw.pos
  have hv : 0<V k u r := hw.2.bpos
  have hv' := v_eq hd.ne' r
  have h₁ : D k u*V k u r≤k-1+u^2 := by
    rw [hv'];exact sub_le_self _ (mul_nonneg (mul_pos hk hu).le (sq_nonneg _))
  refine ⟨hk,hu,hd,?_,by linarith only [(mul_pos hd hv).trans_le h₁]⟩
  by_contra! hn
  have hg := hw.2
  rw [radial,mixed] at hg
  have h₂ : D k u*A k u r≤k*(2*u+1-k)*r^2 := by
    rw [a_eq hd.ne']
    exact add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos hu.le (sub_nonpos.mpr hn))
  have hm := mul_le_mul h₂ h₁ (mul_pos hd hv).le ((mul_pos hd hg.1).trans_le h₂).le
  have hs : ((1-k-u)*r)^2 < 4*A k u r*V k u r := hg.2
  linarith only [mul_lt_mul_of_pos_left hs (sq_pos_of_pos hd),hm,
    mul_le_mul_of_nonneg_right (quadratic_bound hk.le hn) (sq_nonneg r)]

theorem coordinate (w : P.Valid) (hd : 0<P.d) (he : P.first=0) :
    ∃ k, Inside k P.u ∧ P=G k P.u P.r := by
  have hs := w.ends hd he.le
  have hn : P.r≠0 := hs.elim (fun h => h.1.ne') (fun h => h.1.ne)
  let k := -P.x/P.r
  have hx : P.x= -k*P.r := by unfold k;field_simp
  have hD : P.slope=P.r*D k P.u := by unfold Base.slope d D;rw [hx];ring
  have hdet : 0<D k P.u := by
    rw [hD] at hs
    rcases hs with h|h
    · exact pos_of_mul_pos_right h.2 h.1.le
    exact pos_of_mul_neg_right h.2 h.1.le
  have hk : 0<k := by
    rcases hs with h|h
    · apply div_pos _ h.1
      apply neg_pos.mpr
      by_contra! ht
      have h₁ : P.u<1+P.v := by
        have h₂ := w.2.1
        unfold Base.a SecWeak.A at h₂
        linarith only [h₂,mul_nonneg ht h.1.le]
      have h₂ : 0<(P.a+2*P.v)*(P.r*P.u) :=
        mul_pos (by linarith only [w.2.1,w.2.bpos]) (mul_pos h.1 w.pos)
      unfold Base.a SecWeak.A at h₂
      unfold first SecWeak.E at he
      linarith only [he,h₂,mul_lt_mul_of_pos_left h₁ h.1,mul_nonneg ht (show 0≤1+P.v by linarith [w.2.bpos])]
    apply div_pos_of_neg_of_neg _ h.1
    unfold d at hd;linarith only [hd,h.1]
  have hv : P.v=V k P.u P.r := by
    have h := v_eq hdet.ne' P.r
    unfold first SecWeak.E at he
    rw [hx] at he
    apply mul_left_cancel₀ (mul_ne_zero hn hdet.ne')
    unfold D at h ⊢
    linear_combination he-P.r*h
  have hp : P=G k P.u P.r := Prod.ext (Prod.ext hx rfl) (Prod.ext rfl hv)
  exact ⟨k,inside hk hdet (hp ▸ w),hp⟩

end Chambers.SecPair.Face
