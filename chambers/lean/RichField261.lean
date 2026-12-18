import RichEnd261
import RichBehind261
open Set
noncomputable section
namespace Chambers.Sct.Rich
open Chambers.Affine
variable {P:Base} {r j:ℝ} {q:Plane}
structure Outer (P:Base) (r:ℝ) : Prop where
  pos : 0<P.a
  time : 0<P.d
  merit : P.first<0
  root : P.cubic r=0
  surplus : 0<Rich.surplus P r
  width : 0<w P r
  amplitude : 0<pressure P r
  disc : 0<D P
theorem Box.outer (h:Box P r) : Outer P r := ⟨h.pos,h.time,h.merit,h.root,h.surplus,h.width,h.amplitude,h.disc⟩
theorem Landing.outer (h:Landing P r) : Outer P r :=
  ⟨h.pos,h.time,h.merit,h.touch.root,h.touch.unpinch h.time h.merit,h.touch.width h.time h.merit,
    h.touch.open_pressure h.time h.merit,h.touch.two h.time h.merit h.pos⟩
theorem Outer.slope (h:Outer P r) : r≠0 := by
  intro e
  have hk:=h.amplitude
  rw [pressure_eq,e,mul_zero] at hk
  linarith only [hk,h.time]
theorem Outer.angle (h:Outer P r) : ¬badInfinity P.W ∧ leadingTag P.W=0 ∧ angularTag P.W=1 := by
  have hh:P.h=P.d-r*u P r := by
    have hr:=h.root
    unfold Base.cubic at hr
    unfold u w;linear_combination hr
  have hx:leadResultant P.W=w P r*((P.a-1+m P r*r)^2+Rich.surplus P r*r^2) := by
    simp [leadResultant,Binary.resultant,Base.W,SecWeak.S,hh,Rich.surplus,u,m,w];ring
  have hy:Chambers.delta P.W= -4*Rich.surplus P r*((r-m P r)^2+Rich.surplus P r)^2 := by
    simp [Chambers.delta,Binary.delta,Base.W,SecWeak.S,hh,Rich.surplus,u,m,w];ring
  have hp:0<leadResultant P.W := by
    rw [hx];exact mul_pos h.width (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos h.surplus (sq_pos_of_ne_zero h.slope)))
  have hd:Chambers.delta P.W<0 := by
    rw [hy];exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) h.surplus)
      (sq_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) h.surplus))
  refine ⟨infinity_regular ((leading_polynomial _).2 (.inl hp.ne')) hd.ne,?_,?_⟩
  · change (if leadResultant P.W<0 then _ else _)=_
    rw [if_neg hp.not_gt]
  change (if 0<Chambers.delta P.W then 3 else 1)=1
  rw [if_neg hd.not_gt]
theorem pole_sign (hk:scale P j≠0) (hj:R P j=0) :
    det P.W (pole P j)=(2*P.a*j-P.h)/scale P j := by
  simp [det,Base.W,SecWeak.S,pole]
  field_simp
  unfold scale
  unfold R at hj
  linear_combination -2*(1-P.a)*hj
theorem axis_zero (hz:vel P.W q=0) (hy:q.2=0) : q=0 ∨ q=(1,0) := by
  have he:=congrArg Prod.snd hz
  rw [Glide.force] at he
  simp [Glide.F,Glide.Q,Glide.T,hy] at he
  rcases he with he|he
  · exact .inl (Prod.ext he hy)
  exact .inr (Prod.ext (by linarith) hy)
theorem Outer.simple (h:Outer P r) : SimpleZeros P.W := by
  intro q hz
  by_cases he:q.2=0
  · rcases axis_zero hz he with rfl|rfl
    · exact (SecWeak.origin ..).2.2.trans_ne one_ne_zero
    exact (SecWeak.other ..).2.2.trans_ne (neg_ne_zero.mpr h.pos.ne')
  obtain ⟨j,hj,hk,rfl⟩:=locate hz he
  rw [pole_sign hk hj]
  apply div_ne_zero _ hk
  have hd:(2*P.a*j-P.h)^2=D P := by unfold D;unfold R at hj;linear_combination 4*P.a*hj
  intro hn;rw [hn] at hd
  linarith only [hd,h.disc]
theorem Outer.angular (h:Outer P r) (q:Plane) (he:ang P.W q=0) : q.1=r*q.2 := by
  have hv: ang P.W q= -(q.1-r*q.2)*((q.1-m P r*q.2)^2+Rich.surplus P r*q.2^2) := by
    have hr:=h.root
    unfold Base.cubic at hr
    simp [ang,hom,Base.W,SecWeak.S,Rich.surplus,m,u,w]
    linear_combination -q.2^3*hr
  by_cases hz:q.2=0
  · rw [hv,hz] at he
    simp at he
    simp [he,hz]
  rw [hv] at he
  exact sub_eq_zero.mp (neg_eq_zero.mp ((mul_eq_zero.mp he).resolve_right
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos h.surplus (sq_pos_of_ne_zero hz))).ne'))
theorem Box.front (h:Box P r) : AlignMark.Forward P.W (1,0) := by
  intro v hn he
  have hx:=h.outer.angular v he
  have hy:v.2≠0:=fun e=>hn (Prod.ext (by simp [hx,e]) e)
  have ha:AlignMark.turn P.W (1,0) v=cap P r*v.2^2 := by
    simp [AlignMark.turn,jac,wedge,act,Base.W,SecWeak.S,hx,cap,L];ring
  rw [ha]
  exact mul_pos h.active (sq_pos_of_ne_zero hy)
end Chambers.Sct.Rich