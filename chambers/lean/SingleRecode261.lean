import SingleCup261
open Set
noncomputable section
namespace Chambers.Flank.Hub
open Well
variable {v : Well} {g j x y a : ℝ}

theorem tall_iff (h : Cup g j x y) :
    floorH j x y<a ↔ 1<a ∧ (j-2)^2<4*(1+j)*a*x*y := by
  rw [floorH,max_lt_iff,div_lt_iff₀ (mul_pos h.l (h.l.trans h.r)),fee,
    div_lt_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) (add_pos zero_lt_one h.pos))]
  ring_nf

theorem unpack (w : v.Inlet) (hp : v.A<0) :
    ∃j x y,Fill v.g j x y v.a ∧ make v.g j x y v.a=v := by
  let r := v.seed/v.A
  have hn : v.seed<v.A*v.b := sub_pos.mp w.other
  have hx : v.b<r := (lt_div_iff_of_neg hp).mpr (by linarith only [hn])
  have hv := w.left.trans hx
  have hd : r*v.A=v.seed := div_mul_cancel₀ _ hp.ne
  let j := 1/v.p
  let x := v.b/r
  let y := v.c/r
  have hp' : 0<j := one_div_pos.mpr w.pos
  have ht : (j-2)*v.g=j*v.A := by unfold j A;field_simp [w.pos.ne']
  have hr : r*(x+y+j-2)=v.a+j-1 := by
    have hh : v.g≠0 := by intro h;have he := w.unit;rw [h,abs_zero] at he;norm_num at he
    have he : r*(1-2*v.p)=1-2*v.p-v.p*(v.b+v.c-1-v.a) := by
      apply mul_right_cancel₀ hh
      unfold seed T A at hd
      linarith only [hd]
    unfold x y j;field_simp [w.pos.ne',hv.ne']
    linarith only [he]
  have hu : Cup v.g j x y :=
    ⟨w.unit,hp',by rw [ht];exact mul_neg_of_pos_of_neg hp' hp,div_pos w.left hv,
      (div_lt_div_iff_of_pos_right hv).mpr w.lower,(div_lt_one hv).mpr hx,
      pos_of_mul_pos_right (by rw [hr];linarith only [w.right,hp']) hv.le⟩
  have ht' : z j x y v.a=r := (div_eq_iff hu.span.ne').mpr hr.symm
  refine ⟨j,x,y,⟨hu,(tall_iff hu).mpr ⟨w.right,?_⟩⟩,?_⟩
  · apply sub_pos.mp
    have he : 4*(1+j)*v.a*x*y-(j-2)^2=(v.width-v.seed^2)*(j/r)^2 := by
      rw [←hd]
      rcases (unit_iff _).mp w.unit with hg|hg <;>
        unfold x y width j A <;> rw [hg] <;>field_simp [w.pos.ne',hv.ne'] <;> ring
    rw [he];exact mul_pos (sub_pos.mpr w.gap) (sq_pos_of_pos (div_pos hp' hv))
  unfold make
  rw [ht']
  simp [x,y,j,hv.ne']
end Chambers.Flank.Hub