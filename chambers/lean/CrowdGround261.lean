import CrowdLine261

/-! Strong alignment with an axis saddle on the positive ray. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Offset (Raw)
variable {p : Raw} {x u y : ℝ} {m : Plane}

theorem Model.disc_neg (h : Model p) : delta p.make<0 := by
  rw [show delta p.make=(1-p.q)^2*(p.B^2+4*(1-p.q)*p.C) by simp [delta,Binary.delta,Raw.make];ring]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos (sub_pos.mpr h.hi)) h.gap
theorem Model.inf (h : Model p) : ¬badInfinity p.make := by
  apply infinity_regular _ h.disc_neg.ne
  rintro ⟨x,y⟩ hn he
  have hm := congrArg Prod.snd he
  have hu := congrArg Prod.fst he
  simp only [hom,Raw.make] at hm hu
  rcases mul_eq_zero.mp (show x*y=0 by simpa using hm) with rfl|rfl
  · simp [h.cp.ne] at hu
    exact hn (by rw [hu];rfl)
  simp [h.lo.ne'] at hu
  exact hn (by rw [hu];rfl)

structure Ground (p : Raw) (x u y : ℝ) : Prop extends Model p where
  flat : p.g=0
  positive : 0<x
  big : x<u
  high : 0<y
  j_eq : p.j=p.q*x*u
  d_eq : p.d= -p.q*(x+u)
  root : p.C*y^2+p.e*y+p.j=0
  heat : 0<p.d+p.B*y

def oppositeY (p : Raw) (y : ℝ) := p.j/(p.C*y)
namespace Ground
variable (h : Ground p x u y)
include h
theorem other : 0<u := h.positive.trans h.big
theorem start : 0<p.j := by rw [h.j_eq];exact mul_pos (mul_pos h.lo h.positive) h.other
theorem falls : p.d<0 := by rw [h.d_eq];exact mul_neg_of_neg_of_pos (neg_neg_of_pos h.lo) (add_pos h.positive h.other)
theorem slope : 0<p.B := pos_of_mul_pos_left (by linarith only [h.falls,h.heat]) h.high.le
theorem low : oppositeY p y<0 := div_neg_of_pos_of_neg h.start (mul_neg_of_neg_of_pos h.toModel.cp h.high)
theorem prod : oppositeY p y*(p.C*y)=p.j := div_mul_cancel₀ _ (mul_ne_zero h.toModel.cp.ne h.high.ne')
theorem sum : p.e= -p.C*(y+oppositeY p y) := by
  apply mul_right_cancel₀ h.high.ne'
  linarith only [h.root,h.prod]
theorem horiz (t : ℝ) : vel p.make (t,0)=(p.q*(t-x)*(t-u),0) := by
  ext <;> simp [vel,hom,Raw.make,h.flat,h.j_eq,h.d_eq];ring
theorem vert (t : ℝ) : vel p.make (0,t)=(p.C*(t-y)*(t-oppositeY p y),0) := by
  ext <;> simp [vel,hom,Raw.make,h.flat,h.sum]
  linarith only [h.prod]
theorem full : Full p.make := by
  apply full_of_three (u:=(x,0)) (v:=(u,0)) (w:=(0,y))
  · simp [h.horiz]
  · simp [h.horiz]
  · simp [h.vert]
  · exact fun he=>h.big.ne (congrArg Prod.fst he)
  · exact fun he=>h.positive.ne' (congrArg Prod.fst he)
  exact fun he=>h.other.ne' (congrArg Prod.fst he)
theorem all (hm : vel p.make m=0) : m=(x,0) ∨ m=(u,0) ∨ m=(0,y) ∨ m=(0,oppositeY p y) := by
  obtain ⟨r,w⟩ := m
  have hh := congrArg Prod.snd hm
  simp [vel,hom,Raw.make,h.flat] at hh
  rcases hh with rfl|rfl
  · rw [h.vert] at hm
    have hu := congrArg Prod.fst hm
    simp [h.toModel.cp.ne,sub_eq_zero] at hu
    rcases hu with rfl|rfl <;> simp
  rw [h.horiz] at hm
  have hu := congrArg Prod.fst hm
  simp [h.lo.ne',sub_eq_zero] at hu
  rcases hu with rfl|rfl <;> simp
end Ground
end Chambers.Fence.Crowd
