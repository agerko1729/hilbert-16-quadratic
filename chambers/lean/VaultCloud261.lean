import VaultPositive261
import VaultGain261
open Set
noncomputable section
namespace Chambers.Fence.Vault
open Chambers.Fence.Fact (Shape)
variable {q a r d : ℝ}

structure Cloud (q a r : ℝ) : Prop where
  lo : 0<q
  hi : q<1
  climb : 0<a
  size : 1/4<r

def length (q a d : ℝ) := L q a 0 d/q
def shape (q a r d : ℝ) : Shape :=
  let e := length q a d
  ⟨q,d,-2-e,r*e^2+1+e⟩

theorem lens : (shape q a r d).E=length q a d := by unfold Shape.E shape;dsimp only;ring
theorem residual : (shape q a r d).X=r*(length q a d)^2 := by unfold Shape.X shape;dsimp only;ring
theorem excess (hq : q≠0) : (shape q a r d).lam=a*(1+d) := by
  unfold Shape.lam Shape.c Shape.d shape length L
  dsimp;field_simp;ring
theorem initial (hq : q≠0) : (shape q a r d).start= -N q a d := by
  have h := excess (a:=a) (r:=r) (d:=d) hq
  change (shape q a r d).d-2*(1+2*q)=a*(1+d) at h
  change 1+2*q-(shape q a r d).d= -N q a d
  unfold N;linarith only [h]

structure Warm (u : Shape) : Prop extends u.Shelter where
  heat : 0<u.score
theorem Warm.unpack {u : Shape} (h : Warm u) :
    ∃ q a r, Cloud q a r ∧ shape q a r u.D=u := by
  have hd : 0<1+u.D := by linarith only [h.right]
  have he := h.toShelter.size
  let a := u.lam/(1+u.D)
  let r := u.X/u.E^2
  have hr : 1/4<r := (lt_div_iff₀ (sq_pos_of_pos he)).mpr (by linarith only [(Shape.base_iff u).mp h.gap])
  refine ⟨u.q,a,r,⟨h.lo,h.hi,div_pos h.toShelter.lpos hd,hr⟩,?_⟩
  have hh : length u.q a u.D=u.E := by
    unfold length L
    apply (div_eq_iff h.lo.ne').mpr
    have ha : a*(1+u.D)=u.lam := div_mul_cancel₀ _ hd.ne'
    linarith only [ha,u.balance]
  have ha : r*u.E^2=u.X := div_mul_cancel₀ _ (pow_ne_zero _ he.ne')
  simp only [shape,hh,ha]
  rw [show -2-u.E=u.s by unfold Shape.E;ring,show u.X+1+u.E=u.P by unfold Shape.X Shape.E;ring]

def pressure (q a r d : ℝ) := a*((1-q)*d-q)+(a/r)*((1+d)/length q a d)-(1+2*q)
def extent (q a r d : ℝ) := (1-q)/q*(gain q a 2 d + (4*r-1)*gain q a 0 d)

namespace Cloud
variable (h : Cloud q a r)
include h
theorem pos : 0<r := (by norm_num : (0:ℝ)<1/4) |>.trans h.size
theorem wide (hd : 0<d) : 0<length q a d := by
  obtain ⟨hq,_,ha,_⟩ := h
  unfold length L;positivity
theorem east (hd : 0<d) : 0<N q a d := by
  obtain ⟨hq,_,ha,_⟩ := h
  unfold N;positivity
theorem base (hd : 0<d) : (shape q a r d).Base := by
  refine ⟨h.lo,h.hi,hd,(Shape.base_iff _).mpr ?_⟩
  rw [lens,residual]
  linarith only [mul_lt_mul_of_pos_right h.size (sq_pos_of_pos (h.wide hd))]
theorem flame (hd : 0<d) : (shape q a r d).score =
    ((1+d)*r*(length q a d)^2)*pressure q a r d := by
  rw [Shape.score,lens,residual,excess h.lo.ne']
  have he := (h.wide hd).ne'
  have hr := h.pos.ne'
  unfold pressure Shape.c shape;dsimp only
  field_simp;ring
theorem angle (hd : 0<d) : (shape q a r d).width = (N q a d)^2 * extent q a r d := by
  have hq := h.lo.ne'
  have ha := (h.east hd).ne'
  unfold Shape.width shape extent gain length L
  dsimp only
  field_simp;ring
theorem warmth (hd : 0<d) : Warm (shape q a r d) ↔ 1<extent q a r d ∧ 0<pressure q a r d := by
  have ht : 0<((1+d)*r*(length q a d)^2) :=
    mul_pos (mul_pos (by linarith only [hd]) h.pos) (sq_pos_of_pos (h.wide hd))
  have hv := sq_pos_of_pos (h.east hd)
  have he : (shape q a r d).start^2<(shape q a r d).width ↔ 1<extent q a r d := by
    rw [initial h.lo.ne',neg_sq,h.angle hd]
    nth_rw 1 [←mul_one ((N q a d)^2)]
    exact mul_lt_mul_iff_right₀ hv
  have hj : 0<(shape q a r d).score ↔ 0<pressure q a r d := by
    rw [h.flame hd,mul_pos_iff_of_pos_left ht]
  refine ⟨fun H => ⟨he.mp H.valid,hj.mp H.heat⟩,fun H => ⟨⟨h.base hd,?_,he.mpr H.1⟩,hj.mpr H.2⟩⟩
  apply sub_pos.mp
  change 0<(shape q a r d).lam
  rw [excess h.lo.ne']
  exact mul_pos h.climb (by linarith only [hd])
end Cloud
end Chambers.Fence.Vault
