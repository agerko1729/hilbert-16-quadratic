import HighPack261

/-! Location of the double root. In the normalized chart the
normal velocity between the two simple marks is positive. The
direction of approach in secant coordinates thus puts the
double root strictly on the negative side of the chord. -/
noncomputable section
namespace Chambers.Chart.Pair.Data
open Chambers.Affine
variable (a : Data)

def normal (p : Plane) := p.1+a.A*a.B*p.2
def chord (p : Plane) := a.normal p+a.A-a.B
def middle := (1/2:ℝ) • (a.L+a.R)

theorem ends (hA : a.A ≠ 0) (hB : a.B ≠ 0) : a.chord a.L = 0 ∧ a.chord a.R = 0 := by
  unfold chord normal L R pt;dsimp only
  constructor <;> field_simp <;> ring

theorem side_mark {x : ℝ} (hx : x ≠ 0) :
    x*a.chord (pt 1 x) = (x+a.A)*(x-a.B) := by
  unfold chord normal pt;dsimp only;field_simp;ring

theorem direction (hk : 1 < a.k) (hA : 0 < a.A) (hB : 0 < a.B) (hd : 0 < a.d) (hh : 0 ≤ a.h) :
    0 < a.normal (vel a.F a.middle) := by
  have he : (4*a.A*a.B)*a.normal (vel a.F a.middle) =
      (a.A+a.B)^2*(a.A*(a.A+a.B)+a.k*((a.A+a.W)^2+a.h)+a.d) := by
    unfold F normal;rw [rect_vel]
    simp [middle,L,R,pt,P,Q,E,C,H,m]
    field_simp;ring
  exact pos_of_mul_pos_right (by rw [he];have := zero_lt_one.trans hk;positivity) (by positivity)

theorem which {x : ℝ} (hB : 0 < a.B) (hx : x ≠ 0) (he : a.chord (pt 1 x) < 0) :
    x < -a.A ∨ 0 < x := by
  rcases lt_or_gt_of_ne hx with hx|hx
  · left
    have hu := mul_pos_of_neg_of_neg hx he
    rw [a.side_mark hx.ne] at hu
    have ht := neg_of_mul_pos_left hu (sub_nonpos.mpr (hx.trans hB).le)
    linarith only [ht]
  exact .inr hx

theorem behind {f : Coeff} {M : Matrix2} {u q : Plane} {i v : ℝ}
    (h : Pushes M u f a.F) (hi : i ≠ 0)
    (hl : act M (-i,0)+u = a.L) (hr : act M (i,0)+u = a.R)
    (hm : vel f 0 = (0,-v)) (hv : 0 < v) (hq : 0 < q.2)
    (hk : 1 < a.k) (hA : 0 < a.A) (hB : 0 < a.B) (hd : 0 < a.d) (hh : 0 ≤ a.h) :
    a.chord (act M q+u) < 0 := by
  have he : a.middle = act M 0+u := by
    unfold middle;rw [←hl,←hr]
    ext <;> simp [act] <;> ring
  have hu := a.direction hk hA hB hd hh
  rw [he,h.forward,hm] at hu
  have hs : a.normal M.2 < 0 := by
    apply neg_of_mul_pos_right _ (neg_nonpos.mpr hv.le)
    unfold normal act at hu;unfold normal
    dsimp only at hu ⊢;linarith only [hu]
  obtain ⟨ha,hb⟩ := a.ends hA.ne' hB.ne'
  rw [←hl] at ha;rw [←hr] at hb
  have hw : a.normal M.1 = 0 := by
    apply (mul_eq_zero.mp _).resolve_left hi
    unfold chord normal act at ha hb;unfold normal
    simp only [Prod.fst_add,Prod.snd_add] at ha hb
    linarith only [ha,hb]
  have h₁ := mul_neg_of_pos_of_neg hq hs
  have h₂ := congrArg (fun z : ℝ => z*q.1) hw
  unfold chord normal act at ha hb ⊢
  unfold normal at h₁ h₂
  simp only [Prod.fst_add,Prod.snd_add] at ha hb ⊢
  linarith only [ha,hb,h₁,h₂]

end Chambers.Chart.Pair.Data
