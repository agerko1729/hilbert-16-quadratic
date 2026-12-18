import NodePatch261

open Set
noncomputable section
namespace Chambers.Node.Pair.Patch
open Chambers.Affine

theorem extract {A r : Matrix2} {k : ℝ} (hA : Nodal A) (hr : Shape r)
    (hx : Rising (make A r) (1,0)) (hk : 0 < k * make A r 3) :
    ∃ w ∈ domain k, encode w = make A r := by
  let a := make A r 3
  have h₃ : A.1.1*r.1.1 + A.2.1*r.1.2 = a := (lead3 _ _).symm
  have h₉ := (horizontal_rising.mp hx).1
  have h₉' : A.1.2*r.1.1 + A.2.2*r.1.2 = 0 := (lead9 _ _).symm.trans h₉
  have hv : r.1.2 < 0 := by simpa [W] using hr (1,0) (by simp)
  have he : determinant A*r.1.2 = -(a*A.1.2) := by
    unfold determinant wedge
    linear_combination A.1.1*h₉'-A.1.2*h₃
  have hp : 0 < a*A.1.2 := by linarith only [he,mul_neg_of_pos_of_neg hA.1 hv]
  have hc : A.1.2 ≠ 0 := right_ne_zero_of_mul hp.ne'
  have hD : determinant A ≠ 0 := hA.1.ne'
  have hT := sq_pos_of_pos hA.2.1
  have hh : determinant A*r.1.1 = a*A.2.2 := by
    unfold determinant wedge
    linear_combination A.2.2*h₃-A.2.1*h₉'
  let b := max (limit₁ r.1.1 r.1.2 r.2.2) (limit₂ a A.1.2 A.2.2 r.2.2)
  have hb : b < r.2.1 := max_lt ((eqv_shape hv).mp hr) ((eqv_rising hp rfl h₉).mp hx)
  let w : Chart := ![A.1.2,trace A,determinant A/(trace A)^2,A.1.1,a,r.2.2,r.2.1-b]
  have hdom : w ∈ domain k := by
    refine ⟨sign_cross (mul_comm k a ▸ hk) hp,hA.2.1,div_pos hA.1 hT,?_,hk,sub_pos.mpr hb⟩
    change 4*(determinant A/(trace A)^2) ≤ 1
    rw [←mul_div_assoc,div_le_one hT]
    exact hA.2.2
  have hd : D w = determinant A := div_mul_cancel₀ _ hT.ne'
  have hy : y w = A.2.2 := by simp [y,w,trace]
  have ha : mat w = A := by
    unfold mat
    rw [hd,hy]
    have he' : (A.1.1*A.2.2-determinant A)/A.1.2 = A.2.1 := by
      unfold determinant wedge
      field_simp
      ring
    simp [w,he']
  have hu : u w = r.1.1 := by
    rw [u,hd,hy,div_eq_iff hD]
    change a*A.2.2=r.1.1*determinant A
    linarith only [hh]
  have hv' : v w = r.1.2 := by
    rw [v,hd,div_eq_iff hD]
    change -(a*A.1.2)=r.1.2*determinant A
    linarith only [he]
  have hb' : bottom w = b := by rw [bottom,hu,hv',hy]; rfl
  have hr' : roots w = r := by rw [roots,hu,hv',hb']; simp [w]
  exact ⟨w,hdom,by rw [encode,ha,hr']⟩

private theorem encode_cont (k : ℝ) : ContinuousOn encode (domain k) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hx (i : Fin 7) : Continuous (fun p : ↥(domain k) => p.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have h₀ (p : ↥(domain k)) : p.val 0 ≠ 0 := right_ne_zero_of_mul p.2.1.ne'
  have ht (p : ↥(domain k)) : D p.val ≠ 0 := (D_pos p.2).ne'
  have hy : Continuous (fun p : ↥(domain k) => y p.val) := (hx 1).sub (hx 3)
  have hd : Continuous (fun p : ↥(domain k) => D p.val) := (hx 2).mul ((hx 1).pow 2)
  have hm : Continuous (fun p : ↥(domain k) => mat p.val) :=
    ((hx 3).prodMk (hx 0)).prodMk (((((hx 3).mul hy).sub hd).div (hx 0) h₀).prodMk hy)
  have hu : Continuous (fun p : ↥(domain k) => u p.val) :=
    ((hx 4).mul hy).div hd ht
  have hv : Continuous (fun p : ↥(domain k) => v p.val) :=
    ((hx 4).mul (hx 0)).neg.div hd ht
  have h₁ : Continuous (fun p : ↥(domain k) => limit₁ (u p.val) (v p.val) (p.val 5)) :=
    ((((hx 5).sub hu).pow 2).div (continuous_const.mul hv)
      (fun p => mul_ne_zero (by norm_num) (neg_v p.2).ne)).sub continuous_const
  have h₂ : Continuous (fun p : ↥(domain k) => limit₂ (p.val 4) (p.val 0) (y p.val) (p.val 5)) :=
    ((hx 4).sub (hy.mul (hx 5))).div (hx 0) h₀
  exact cont hm ((hu.prodMk hv).prodMk (((h₁.max h₂).add (hx 6)).prodMk (hx 5)))

private theorem blend_pos {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : t ∈ Icc 0 1) :
    0 < (1-t)*x+t*y := by
  rcases eq_or_lt_of_le ht.1 with h|h
  · simpa [←h] using hx
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hx.le) (mul_pos h hy)

private theorem joined {k : ℝ} {w z : Chart} (hw : w ∈ domain k) (hz : z ∈ domain k) :
    JoinedIn (domain k) w z := by
  let F := fun t : ℝ => (1-t) • w + t • z
  have hF : Continuous F := by unfold F; fun_prop
  apply JoinedIn.ofLine hF.continuousOn (by simp [F]) (by simp [F])
  rintro _ ⟨t,ht,rfl⟩
  have hs (i : Fin 7) (h₁ : 0 < k*w i) (h₂ : 0 < k*z i) : 0 < k*F t i := by
    change 0 < k*((1-t)*w i+t*z i)
    nlinarith only [blend_pos h₁ h₂ ht]
  refine ⟨hs 0 hw.1 hz.1,blend_pos hw.2.1 hz.2.1 ht,blend_pos hw.2.2.1 hz.2.2.1 ht,?_,
    hs 4 hw.2.2.2.2.1 hz.2.2.2.2.1,blend_pos hw.2.2.2.2.2 hz.2.2.2.2.2 ht⟩
  change 4*((1-t)*w 2+t*z 2) ≤ 1
  nlinarith only [mul_le_mul_of_nonneg_left hw.2.2.2.1 (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left hz.2.2.2.1 ht.1]

theorem same_sign {A r B s : Matrix2} (hA : Nodal A) (hr : Shape r)
    (hx : Rising (make A r) (1,0)) (hB : Nodal B) (hs : Shape s)
    (hy : Rising (make B s) (1,0)) (hk : 0 < make A r 3 * make B s 3) :
    JoinedIn (Locus 0 3) (make A r) (make B s) := by
  obtain ⟨w,hw,he⟩ := extract hA hr hx (mul_self_pos.mpr (left_ne_zero_of_mul hk.ne'))
  obtain ⟨z,hz,hf⟩ := extract hB hs hy hk
  have hi : encode '' domain (make A r 3) ⊆ Locus 0 3 := by
    rintro _ ⟨w',hw',rfl⟩
    exact build hw'
  rw [←he,←hf]
  exact ((joined hw hz).map (encode_cont _)).mono hi

end Chambers.Node.Pair.Patch
