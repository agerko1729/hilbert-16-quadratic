import WheelSafe261
import TestCone261
open Set Function
noncomputable section
namespace Chambers.Tests
open Chambers.Affine
open Chambers.Offset (Raw)
variable {p : Raw} {m n : Plane}

def right (p : Raw) : Raw := ⟨p.q,-p.B,p.C,-p.d,p.e,p.j,-p.g⟩
def down (p : Raw) : Raw := ⟨p.q,-p.B,p.C,p.d,-p.e,p.j,-p.g⟩
def mx : Matrix2 := ((-1,0),(0,1))
def my : Matrix2 := ((1,0),(0,-1))
def X (m : Plane) := (-m.1,m.2)
def Y (m : Plane) := (m.1,-m.2)
theorem mx_formula (m : Plane) : act mx m + 0=X m := by ext <;> simp [mx,act,X]
theorem my_formula (m : Plane) : act my m + 0=Y m := by ext <;> simp [my,act,Y]

theorem map_right (p : Raw) : Pushes mx 0 (-p.make) (right p).make := by
  constructor
  · norm_num [mx,determinant,wedge]
  intro z
  simp only [ext_apply,pairH,smul_zero,add_zero]
  ext <;> simp [mx,right,Raw.make,act,hom] <;> ring

theorem map_down (p : Raw) : Pushes my 0 p.make (down p).make := by
  constructor
  · norm_num [my,determinant,wedge]
  intro z
  simp only [ext_apply,pairH,smul_zero,add_zero]
  ext <;> simp [my,down,Raw.make,act,hom] <;> ring

structure At (f : Coeff) (m : Plane) : Prop where
  zero : vel f m = 0
  det : 0 < Chambers.det f m
  showUp : Present (field f) m

theorem At.rev {f : Coeff} (h : At f m) : At (-f) m :=
  ⟨by rw [Node.neg_vel,h.zero,neg_zero],by rw [Node.neg_det];exact h.det,Wheel.present_rev h.showUp⟩
theorem At.push {f g : Coeff} {M : Matrix2} {u : Plane} (h : At f m) (c : Pushes M u f g) :
    At g (act M m+u) :=
  ⟨(by rw [c.forward,h.zero,act_zero]),by rw [(c.eigenvalues m).2];exact h.det,Wheel.present_push c h.showUp⟩
theorem At.mirror (h : At p.make m) : At (right p).make (X m) := mx_formula m ▸ h.rev.push (map_right p)
theorem At.lower (h : At p.make m) : At (down p).make (Y m) := my_formula m ▸ h.push (map_down p)

def limits (p : Raw) :=
  (p.q<0 ∧ p.B^2+4*(1-p.q)*p.C<0) ∨ (0<p.q ∧ p.q<1 ∧ 0<p.C)

structure Dual (p : Raw) (m n : Plane) : Prop where
  offset : 0<p.N
  range : limits p
  top : At p.make m
  bottom : At p.make n
  hi : 0<m.2
  lo : n.2<0

namespace Dual
variable (h : Dual p m n)
include h
theorem mirror : Dual (right p) (X m) (X n) :=
  ⟨by simpa [right,Raw.N] using h.offset,by simpa [limits,right] using h.range,h.top.mirror,h.bottom.mirror,h.hi,h.lo⟩
theorem lower : Dual (down p) (Y n) (Y m) :=
  ⟨by simpa [down,Raw.N] using h.offset,by simpa [limits,down] using h.range,h.bottom.lower,h.top.lower,
    neg_pos.mpr h.lo,neg_neg_of_pos h.hi⟩

theorem excess_lt (hq : 0<p.q) (hq' : p.q<1) (hc : 0<p.C) : excess p < 0 := by
  obtain ⟨w⟩ := roots h.offset
  have hp : w.params.indefinite := ⟨div_pos w.hr w.hs,div_pos hc (sq_pos_of_ne_zero w.B_ne),hq,hq'⟩
  have he := h.top.showUp
  have he' := h.bottom.showUp
  have hz := h.top.zero
  have hv := h.bottom.zero
  rw [←field_eval,spec] at hz hv
  rw [spec] at he he'
  let u := w.params.flipConjugacy hp.1.ne'
  have ha := present_match (w.params.saddleRange_of_cases (.inl hp)) (w.change.equilibrium hz)
    (Roots.mot w h.hi) (he.map w.change (Roots.scalar w m))
  have hy : 0 < (u.map (w.change.map n)).2 := div_pos (neg_pos.mpr (Roots.neg w h.lo)) hp.1
  have hb := present_match (w.params.flipped.saddleRange_of_cases (.inl (w.params.flipped_indefinite hp)))
    (u.equilibrium (w.change.equilibrium hv)) hy
    ((he'.map w.change (Roots.scalar w n)).map u (flip_trace hp.1 _))
  exact (excess_sign w).mpr ((residues hp ha hb).1.trans_lt hp.2.1)

theorem cones : cone p ∨ cone (right p) := by
  have hB := left_ne_zero_of_mul (left_ne_zero_of_mul h.offset.ne')
  change p.B ≠ 0 at hB
  rcases h.range with ⟨hq,hi⟩|⟨hq,hl,hc⟩
  · rcases lt_or_gt_of_ne hB with hb|hb
    · exact .inl ⟨h.offset,.inl ⟨hq,hb,hi⟩⟩
    exact .inr ⟨h.mirror.offset,.inl ⟨hq,neg_neg_of_pos hb,by simpa [right] using hi⟩⟩
  rcases lt_or_gt_of_ne hB with hb|hb
  · exact .inr ⟨h.mirror.offset,.inr ⟨hq,hl,hc,neg_pos.mpr hb,h.mirror.excess_lt hq hl hc⟩⟩
  exact .inl ⟨h.offset,.inr ⟨hq,hl,hc,hb,h.excess_lt hq hl hc⟩⟩

end Dual
end Chambers.Tests
