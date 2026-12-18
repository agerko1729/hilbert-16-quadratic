import SingleArch261
open Set
noncomputable section
namespace Chambers.Flank.Arch
open Well
variable {g j x a t : ℝ} {v : Well}

theorem unpack (h : v.Stream) (hp : 0<v.A) :
    ∃j x t,Lift v.g j x v.a t ∧ 0<t ∧ make v.g j x v.a t=v := by
  let j := 1/v.p
  let x := v.b/(v.b+v.c)
  let t := -v.seed/v.A-v.a
  have ha := zero_lt_one.trans h.right
  have ht : 0<t := by
    have he := h.top
    rw [h.toWide.flow ha.ne'] at he
    have ho := pos_of_mul_pos_right he (div_pos (sub_pos.mpr h.right) ha).le
    exact sub_pos.mpr ((lt_div_iff₀ hp).mpr (by linarith only [ho]))
  have hu := h.left.trans h.lower
  have hh := add_pos h.left hu
  have hs : scale j v.a t=v.b+v.c := by
    have hg : v.g≠0 := by intro he; have hm := h.unit;rw [he,abs_zero] at hm;norm_num at hm
    have hz : 1-2*v.p≠0 := left_ne_zero_of_mul hp.ne'
    unfold scale j t
    field_simp [h.pos.ne',hp.ne']
    unfold seed T A;ring
  have hj : 1<j := by
    by_contra! hn
    unfold scale at hs
    linarith only [hs,hh,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) (add_pos ha zero_lt_one).le,
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hn.trans (by norm_num : (1:ℝ)≤2))) ht.le]
  have hf : Floor v.g j x := by
    have he : (j-2)*v.g=j*v.A := by unfold j A;field_simp [h.pos.ne']
    exact ⟨h.unit,hj,he.symm ▸ mul_pos (zero_lt_one.trans hj) hp,div_pos h.left hh,
      (div_lt_iff₀ hh).mpr (by linarith only [h.lower])⟩
  have he : make v.g j x v.a t = v := by
    unfold make
    rw [hs]
    have hd : x*(v.b+v.c)=v.b := div_mul_cancel₀ _ hh.ne'
    rw [hd,show (1-x)*(v.b+v.c)=v.c by linarith only [hd]]
    simp [j]
  have hk := hf.factor (h.right.trans (lt_add_of_pos_right v.a ht))
  rw [he] at hk
  have hx : 0<sign j x v.a t := pos_of_mul_pos_right (hk ▸ h.merit) (mul_pos hp (by linarith only [h.right,ht])).le
  exact ⟨j,x,t,⟨hf,h.right,hs.symm ▸ hh,hf.angle.mp (by rw [he];exact h.gap),hx⟩,ht,he⟩
end Chambers.Flank.Arch