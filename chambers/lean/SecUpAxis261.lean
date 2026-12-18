import SecUpMove261
import SecUpLine261

/-! The real angular direction lies strictly between
the two lines tangent at the saddle. The determinant
of the radial form, in an angular slope basis, gives
the required strict inequality. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecPair.Up
open Chambers.Affine Wheel
variable {f : Coeff} {s t q z : ℝ}

theorem positive_disc {a b c : ℝ} (ha : 0<a) (h : ∀ x : ℝ,0<a*x^2+b*x+c) : b^2<4*a*c := by
  have hv := h (-b/(2*a))
  field_simp at hv
  nlinarith only [hv]

namespace Root
variable (h : Root f)
include h

theorem between (hz : ang f (q,1)=0) : eig f q<0 := by
  let a:=f 1-f 7*q
  let b:=f 8+f 7*q
  let U:=amp f
  let e:=eig f q
  let J:=Up.power f (q,1)
  let K:=(hom f (q,1) 0).2
  let B:=a*(K-J)-b*e
  have hv : K<0 := h.negative hz
  have hu : U=a^2-f 7*e := by unfold U a e amp eig;ring
  have hd : det f 0=a*b+f 7*J := by simp [det,a,b,J,Up.power];ring
  obtain ⟨h₁,h₂,h₃⟩ := h.relations
  have hw (z : ℝ) : base f (z+q,1)=U*z^2+B*z-K*J := by
    have he := hz
    simp [ang,hom,h₁,h₂,h₃] at he
    simp [base,U,amp,B,a,b,K,J,e,eig,Up.power,hom,h₂,h₃]
    linear_combination (f 7*(z+q)+f 8)*he
  have hp := positive_disc (a:=U) (b:=B) (c:= -K*J) h.amp_pos (by
    intro z;have hl:=h.base_eq (z+q);rw [hw] at hl;linarith only [hl])
  have he : 4*U*(-K*J)-B^2=4*K*e*det f 0-(a*(K+J)+b*e)^2 := by rw [hu,hd];unfold B;ring
  have hm : 0<(K*det f 0)*e := by linarith only [hp,he,sq_nonneg (a*(K+J)+b*e)]
  exact neg_of_mul_pos_right hm (mul_neg_of_neg_of_pos hv h.sole.2.1).le

theorem nonzero (hq : axis f≤q) : ang f (q,1)≠0 := fun he => (h.above hq).not_gt (h.between he)

theorem line_eq (s t q y : ℝ) :
    wedge (vel (moved f s t) (line q y)) (q,1)=y*(eig f q+t*q-s-y*ang f (q,1)) := by
  obtain ⟨h₁,h₂,h₃⟩ := h.relations
  simp [vel,hom,moved,line,wedge,eig,ang,h₁,h₂,h₃,h.origin.1,h.origin.2];ring

theorem high_clear {K : Set Plane} (w : ∀ p∈closure (inner K),p≠0→0<spin f p)
    (hq : axis f≤q) (he : eig f q+t*q-s=0 ∨ ∃ y : ℝ,y≠0 ∧ vel (moved f s t) (line q y)=0) :
    clear (moved f s t) K q := by
  intro p hp hh hg
  have hm : p=line q p.2 := by unfold ht at hh;exact Prod.ext (by dsimp [line];linarith only [hh]) rfl
  have hn : p≠0 := by intro h;rw [h] at hh;simp [ht] at hh
  have hk := spin_move (show 0<spin (moved f s t) p by rw [spin_eq];exact w p hp hn)
  have hy : p.2≠0 := by
    intro he;rw [he] at hm
    have he : p=peg 1 := by simpa [line,peg] using hm
    exact hk (he.symm ▸ (h.knots s t).2)
  rw [hm,h.line_eq] at hg
  have hg := (mul_eq_zero.mp hg).resolve_left hy
  rcases he with he|⟨y,hy',he⟩
  · exact mul_ne_zero hy (h.nonzero hq) (by linarith only [hg,he])
  have hv := h.line_eq s t q y
  rw [he,show wedge 0 (q,1)=0 by simp [wedge]] at hv
  have hv := (mul_eq_zero.mp hv.symm).resolve_left hy'
  have he' : p.2=y := mul_right_cancel₀ (h.nonzero hq) (by linarith only [hv,hg])
  rw [hm,he'] at hk
  exact hk he

end Root
end Chambers.SecPair.Up
