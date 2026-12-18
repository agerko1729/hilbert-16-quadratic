import SkiesFavor261

/-! Relating the divided difference to the velocity determinant
of the actual quadratic field in affine and boundary charts. -/
open Set Function
noncomputable section
namespace Chambers.Skies.TiltStep
open Chambers.Affine Wheel Trine
def frame (r : Par) (g d : ℝ) : Matrix2 := ((d/g,beta r/(g*d)),(0,alpha r*g/d))
def basePt (r : Par) (d : ℝ) : Plane := (0,L r*(a r-j r)/d)
def xy (g x y : ℝ) : Plane := (g*x,y/g)
def point (g : ℝ) := xy g 1 (-1)
def yNext (r : Par) (x y s : ℝ) := y+L r*t r (x-s) (y+s)
def Qv (x y s : ℝ) := x*(y+s)-s*(x-s)
def Pv (K R X b c x y s : ℝ) := K*((x-s)+R*(y+s))*line b c x y s+X*Qv x y s

structure Fit (w : Data) (g K R X b c : ℝ) : Prop where
  ne : g≠0
  hk : w.k=K
  dif : w.A-w.v=g*(R-1)
  prod : w.A*w.v=g^2*R
  ex : w.excess=g^2*X
  B : w.B=g*b
  C : w.C=g*c

variable {w z : Data} {g d K R X b c n : ℝ} {r : Par}
theorem Fit.split (h : Fit w g K R X b c) (x y s : ℝ) :
    w.arcSplit (xy g x y,s)=g*line b c x y s := by
  unfold Data.arcSplit xy line;dsimp;rw [h.B,h.C];field_simp [h.ne]
theorem Fit.high (h : Fit w g K R X b c) (hr : w.Roots) (x y s : ℝ) :
    hom w.f (xy g x y) s=(g^2*Pv K R X b c x y s,Qv x y s) := by
  have hb : w.arcBridge (xy g x y,s)=g*(x-s+R*(y+s)) := by
    unfold Data.arcBridge xy;dsimp;rw [h.dif,h.prod];field_simp [h.ne];ring
  have hq : Data.arcQ (xy g x y,s)=Qv x y s := by unfold Data.arcQ xy Qv;dsimp;field_simp [h.ne];ring
  have hh := hr.high_move (xy g x y,s)
  rw [hb,hq,h.split,h.ex,h.hk] at hh
  refine hh.trans ?_
  unfold Pv;congr 1;ring
theorem xy_fst (hg : g≠0) (q : Plane) : xy g (q.1/g) (g*q.2)=q := by
  unfold xy;rw [mul_div_cancel₀ _ hg,mul_div_cancel_left₀ _ hg]
theorem frame_id (r : Par) (hg : g≠0) (hd : d≠0) (x y s : ℝ) :
    act (frame r g d) (xy g x y)+s • basePt r d=xy d x (yNext r x y s) := by
  ext <;> simp [frame,act,xy,basePt,yNext,alpha,beta,t] <;> field_simp <;> ring
theorem direct (hg : g≠0) (hd : d≠0) (ha : 0<alpha r) : 0<determinant (frame r g d) := by
  rw [show determinant (frame r g d)=alpha r by simp [frame,determinant,wedge];field_simp]
  exact ha
theorem point_id (r : Par) (hg : g≠0) (hd : d≠0) :
    act (frame r g d) (point g)+basePt r d=point d := by
  simpa [point,yNext,t] using frame_id r hg hd 1 (-1) 1

def Input (w : Data) (g : ℝ) (r : Par) (b c : ℝ) := Fit w g (k r) (p r) (F r) b c
def Output (w : Data) (d : ℝ) (r : Par) (n b c : ℝ) :=
  Fit w d (k r) (pn r) (Fn r) ((1+L r*n)*b) ((1+L r*n)*c)

theorem vel_rot (r : Par) (n b c x y s : ℝ) :
    (alpha r*Qv x y s+beta r*Pv (k r) (p r) (F r) b c x y s)*
      Pv (k r) (pn r) (Fn r) ((1+L r*n)*b) ((1+L r*n)*c) x (yNext r x y s) s-
    Pv (k r) (p r) (F r) b c x y s*Qv x (yNext r x y s) s=L r*actual r n b c x y s := by
  have he : Qv x (yNext r x y s) s=Qv x y s+L r*(x*t r (x-s) (y+s)) := by unfold Qv yNext;ring
  unfold Pv;rw [he,yNext,line_diff,add_right_comm y _ s]
  exact rot r (x-s) (y+s) _ _ _ _

theorem velocity (hw : w.Roots) (hz : z.Roots)
    (hi : Input w g r b c) (ho : Output z d r n b c) (q : Plane) (s : ℝ) :
    wedge (act (frame r g d) (hom w.f q s))
      (hom z.f (act (frame r g d) q+s • basePt r d) s)=
      -(g*d)*L r*actual r n b c (q.1/g) (g*q.2) s := by
  unfold Input at hi;unfold Output at ho
  let x := q.1/g
  let y := g*q.2
  change wedge _ _= -(g*d)*L r*actual r n b c x y s
  rw [show q=xy g x y from (xy_fst hi.ne q).symm,frame_id _ hi.ne ho.ne,hi.high hw,ho.high hz]
  rw [mul_assoc,←vel_rot]
  simp only [frame,act,wedge]
  field_simp [hi.ne,ho.ne];ring
end Chambers.Skies.TiltStep