import AxisQuart261

/-! Both sides of all three aligned directions meet
a single vacant chamber. -/
open Set
noncomputable section
namespace Chambers.AxisThree
open Chambers.Affine Chart Wheel
variable {f : Coeff}

theorem basic (z : Data) (hz : z.Good) : JoinedIn U z.chosen (B 1).chosen := by
  obtain ⟨hk,ha,hc,hs,ht,hb⟩ := hz
  have hz : z.Good := ⟨hk,ha,hc,hs,ht,hb⟩
  have hp (s : ℝ) (hs : 0 < z.s*s) (hk : 1 < z.k) : JoinedIn U z.chosen (H s).chosen :=
    Data.connect hz (hgood (right_ne_zero_of_mul hs.ne')) ⟨hs,.inl ⟨hk,by norm_num [H]⟩⟩
  have hq (s : ℝ) (hs : 0 < z.s*s) (hk : z.k < 1) (hb : 0 < z.b) :
      JoinedIn U z.chosen (B s).chosen :=
    Data.connect hz (bgood (right_ne_zero_of_mul hs.ne'))
      ⟨hs,.inr ⟨hk,by norm_num [B],mul_pos hb (by norm_num [B])⟩⟩
  have hr (s : ℝ) (hs : 0 < z.s*s) (hk : z.k < 1) (hb : z.b < 0) :
      JoinedIn U z.chosen (C s).chosen :=
    Data.connect hz (cgood (right_ne_zero_of_mul hs.ne'))
      ⟨hs,.inr ⟨hk,by norm_num [C],mul_pos_of_neg_of_neg hb (by norm_num [C])⟩⟩
  rcases lt_or_gt_of_ne ht with ht|ht
  swap
  · rcases lt_or_gt_of_ne hs with hs|hs
    · exact (hp (-1) (by simpa) ht).trans lower
    exact (hp 1 (by simpa) ht).trans (first.trans second.symm)
  have hm : z.b ≠ 0 := by
    intro he; rw [he,zero_pow (by norm_num)] at hb
    exact hb.not_gt (mul_pos (mul_pos (by norm_num) (sub_pos.mpr ht)) (ha.trans hc))
  rcases lt_or_gt_of_ne hs with hs|hs <;> rcases lt_or_gt_of_ne hm with hm|hm
  · exact (hr (-1) (by simpa) ht hm).trans third.symm
  · exact (hq (-1) (by simpa) ht hm).trans second.symm
  · exact (hr 1 (by simpa) ht hm).trans (fourth.symm.trans second.symm)
  exact hq 1 (by simpa) ht hm

theorem joined (hf : f ∈ U) (hv : NoOrbit f) (hr : profile f = (3,1,2,1))
    (h : AlignTrio.Reached f) : JoinedIn U f (B 1).chosen := by
  obtain ⟨g,p,q,hj,h,hz⟩ := h
  have hg := (Duet.joined_profile hj).symm.trans hr
  have hidx := (Zeros.profile_index hf).2
  have hl : leadingTag f = 2 := by
    simp only [profile,Zeros.counts,Prod.mk.injEq] at hr
    omega
  have hl' := (tags_eq (mk_eq_of_joined hj.joined_subtype)).2.symm.trans hl
  obtain ⟨k,u,v,ht,hK,hp,hy⟩ := Trio.horizontal hj.target_mem hl' h hz
  obtain ⟨z,d,h₁,h₂,rfl⟩ := extract ht.target_mem ((Duet.joined_profile ht).symm.trans hg) hK hp hy
  exact ((hj.trans ht).trans (z.ascend h₁ h₂ ht.target_mem (Duet.Hyper.vacancy (hj.trans ht) hv))).trans
    (basic z h₁)

end Chambers.AxisThree