import AscendDuetCore261
import AscendDuetStation261
import AscendDuetBelow261

/-! A mark-preserving profile bound on a positive linear variation. -/
open Set
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles Saddle One.Stable
open FourCycles.One (Pi index scaleRatio)
variable {p : Params} {m : Plane} {t : ℝ} {b : Positive.Profile}

def rise (p : Params) : ℝ := p.α*(1+p.A)/p.A
def tilt (p : Params) : Drive := ⟨0,rise p,0⟩
def move (p : Params) (t : ℝ) : Params := (tilt p).shift p t
theorem eval_tilt (p : Params) (y : ℝ) : (tilt p).eval y=rise p*y := by simp [tilt,Drive.eval]
theorem move_e (p : Params) (t : ℝ) : (move p t).e=p.e+t*rise p := rfl
theorem move_zero (p : Params) : move p 0=p := (tilt p).zero p
theorem move_C (p : Params) (t : ℝ) : (move p t).C=p.C := by simp [move,tilt,Drive.shift]
theorem move_j (p : Params) (t : ℝ) : (move p t).j=p.j := by simp [move,tilt,Drive.shift]
theorem move_eq (p : Params) (t : ℝ) : move p t=fit p (p.A,p.e+t*rise p,p.j) := by
  simp [move,Drive.shift,tilt,fit]
theorem higher (h : LargerSide p) (t : ℝ) : LargerSide (move p t) := by
  rw [move_eq]
  exact ⟨h.pos,h.left,h.right,h.contrast,h.theta⟩

theorem Reach.pitch (h : Reach p b) (hd : b.d<0) : ShortPitch p (tilt p) := by
  have w := h.toCold.straight hd
  have ha := h.pos
  have hu : 0<rise p := div_pos (mul_pos w.pole (by linarith)) ha
  have hi : 0 < index p := div_pos w.k w.q
  have hv : 1<Pi b := lt_of_lt_of_le (by nlinarith only [hi]) h.cutoff
  have he := One.scaleRatio_eq h.repr
  rw [←h.repr.A] at he
  change scaleRatio p=b.u*(Pi b-1) at he
  refine ⟨w,fun y hy=> (eval_tilt p y).symm ▸ mul_pos hu hy,rfl,he.symm ▸ mul_pos b.u_pos (sub_pos.mpr hv),?_,?_⟩
  · intro t ht
    rw [Drive.shifted_β,eval_tilt,show t*(rise p*(-1))/(1+p.A)= -(t*(p.α/p.A)) by unfold rise;field_simp]
    exact sub_le_sub_left (mul_le_of_le_one_left (div_pos w.pole ha).le ht.2) _
  rw [Drive.shifted_α,eval_tilt]
  unfold rise
  field_simp;ring

theorem Reach.raise (h : Reach p b) (hd : b.d<0) (ht : t∈Icc 0 1) : ∃u,Reach (move p t) u := by
  let v := move p t
  let w := h.pitch hd
  have hl := higher h.toLargerSide t
  have he : Positive.correction v 0=Positive.correction p 0 := by
    unfold v;rw [move,w.correction,eval_tilt,mul_zero,mul_zero,sub_zero]
  obtain ⟨u,hu⟩ := One.represented hl.pos hl.left (left_k hl) hl.theta (he.trans_lt w.old.corner)
  have hv : u.u=b.u := by
    rw [hu.u_eq,h.repr.u_eq,move_eq];rfl
  have hf : u.ρ*u.S=b.ρ*b.S := by
    rw [hu.correction_eq,h.repr.correction_eq,hv,zero_sub,zero_add,zero_sub,zero_add] at he
    apply mul_left_cancel₀ b.u_pos.ne'
    linarith only [he]
  have hp : Pi u=Pi b := by rw [Pi,Pi,hu.A,h.repr.A,hf];rfl
  have hh : 0≤v.α := by
    unfold v;rw [move,w.alpha_eq];exact mul_nonneg (sub_nonneg.mpr ht.2) w.pole.le
  have hs : u.d≤0 := by
    have hi := mul_nonneg (add_pos zero_lt_one hl.pos).le hh
    rw [hu.shift_eq] at hi
    exact nonpos_of_mul_nonneg_right (nonneg_of_mul_nonneg_left hi (add_pos hl.pos u.S_pos)) (neg_neg_of_pos u.u_pos)
  have hc : 1<u.S := by
    have hb : 0<v.R (-1) := (div_pos_iff_of_pos_right (add_pos zero_lt_one hl.pos)).mp (w.beta ht)
    rw [(Fence.Two.levels hu).2] at hb
    exact sub_pos.mp (pos_of_mul_pos_right hb (mul_pos u.u_pos (add_pos u.ρ_pos zero_lt_one)).le)
  refine ⟨u,⟨hl,hu,hs,hc⟩,hp.symm ▸ h.cutoff,fun h'=>hp.symm ▸ h.large h',?_⟩
  rw [mul_assoc,hf,←mul_assoc,move_eq]
  exact h.bound

theorem Core.route (h : Core p m) : ∃b,Reach p b ∧ b.d<0 ∧ Nonempty (Flights p) := by
  obtain ⟨b,hb⟩ := h.toData.profile
  have hd := h.toData.cold hb h.cool
  obtain ⟨G,hG⟩ := h.mark
  obtain ⟨s⟩ := (regular_nest h.toLargerSide.hp h.high).flight G hG
  exact ⟨b,coldReach (h.toData.asCold h.cool hb) hd s (h.toData.bound hb),hd,⟨s⟩⟩

end Chambers.Ascend.Duets
