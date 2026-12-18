import RichMotion261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Rich
open Chambers.Affine Wheel Cut
variable {P : Base} {r : ℝ} {p : Plane}
def Z (r:ℝ) (p:Plane) := p.1-r*p.2
theorem normal (hr:P.cubic r=0) (p:Plane) :
    Z r (vel P.W p)=r*Z r p*(Z r p-1)+p.2*(L P r*Z r p-(1+r^2)) := by
  unfold Base.cubic at hr
  rw [Glide.force]
  unfold Z L Glide.F Glide.I Glide.Q Glide.T Glide.c
  dsimp
  linear_combination p.2^2*hr
theorem trace (p:Plane) : tr P.W p=P.d*p.1-Glide.K P*p.2 := by
  simp [Base.W,SecWeak.S,tr,Glide.K];ring
theorem pressure_eq (P : Base) (r:ℝ) : pressure P r= -Glide.K P*r-P.d := by
  unfold pressure L w Glide.K;ring
structure Box (P : Base) (r : ℝ) : Prop where
  pos : 0<P.a
  time : 0<P.d
  merit : P.first<0
  root : P.cubic r=0
  surplus : 0<Rich.surplus P r
  width : 0<w P r
  axis : 0<L P r
  active : 0<cap P r
  amplitude : 0<pressure P r
  other : ∀p,vel P.W p=0 → p.2≠0 → 1+r^2<L P r*Z r p
  disc : 0<D P
namespace Box
variable (h : Box P r)
include h
theorem slope : r≠0 := by
  intro e
  have he:=h.amplitude
  rw [pressure_eq,e,mul_zero] at he
  linarith only [he,h.time]
theorem center : lo P<r ∧ r<hi P := by
  obtain ⟨hl,hu,hl',hu',he,hf⟩:=colors h.pos
  have hk : 0<(r-lo P)*(hi P-r) := by
    rw [show (r-lo P)*(hi P-r)=cap P r by unfold cap L;linear_combination r*he-hf]
    exact h.active
  rcases mul_pos_iff.mp hk with hh|hh
  · exact ⟨sub_pos.mp hh.1,sub_pos.mp hh.2⟩
  linarith only [hl',hu',hh.1,hh.2]
theorem unique {s:ℝ} (he:P.cubic s=0) : s=r := by
  rw [split P r s h.root] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (add_pos_of_nonneg_of_pos (sq_nonneg _) h.surplus).ne')
theorem turns (c:ℝ) (he:eigen P c) : P.cubic c≠0 := by
  intro hc
  rw [h.unique hc] at he
  have ht:=h.active
  unfold eigen at he
  unfold cap L at ht
  linarith only [he,ht]
theorem far (hz:vel P.W p=0) (hn:p.2≠0) : 1<Z r p := by
  have he:=h.other _ hz hn
  have ha:=h.active
  unfold cap at ha
  exact lt_of_mul_lt_mul_left (by linarith only [he,ha]) h.axis.le
theorem localRim : Sectorial P := by
  refine ⟨h.pos,h.turns,?_⟩
  intro K hg q hq hz
  have hy : q.2=0 := by
    by_contra he
    obtain ⟨hl,hu,_⟩:=colors h.pos
    have he' : cone P q := ⟨hl.blocks h.pos (h.turns _ hl) hg (Guard.rim_closure hq),
      hu.blocks h.pos (h.turns _ hu) hg (Guard.rim_closure hq)⟩
    exact (h.far hz he).not_ge (he'.weak h.center.1 h.center.2)
  have hn : q.1≠0 := fun he => hg.nonzero hq.1 (Prod.ext he hy)
  have he:=congrArg Prod.snd hz
  rw [Glide.force] at he
  simp [Glide.F,Glide.Q,Glide.T,hy,hn] at he
  exact Prod.ext (by linarith only [he]) hy
theorem reverse (hz:vel P.W p=0) (hn:p.2≠0) : r*p.2<0 ∧ tr P.W p<0 := by
  have hv:=h.far hz hn
  have hd:=sub_pos.mpr (h.other _ hz hn)
  have he:=normal h.root p
  rw [hz,show Z r 0=0 by simp [Z]] at he
  have hk:=mul_pos (zero_lt_one.trans hv) (sub_pos.mpr hv)
  constructor
  · apply neg_of_mul_neg_left _ hd.le
    have hh:=mul_pos (sq_pos_of_ne_zero h.slope) hk
    have he' := congrArg (fun x:ℝ=>r*x) he
    linarith only [he',hh]
  apply neg_of_mul_neg_left _ hd.le
  have hh : tr P.W p*(L P r*Z r p-(1+r^2))=
      -(pressure P r+P.d*cap P r)*(Z r p*(Z r p-1))-P.d*cap P r*Z r p := by
    rw [trace,pressure_eq]
    unfold cap Z at *
    linear_combination -(P.d*r-Glide.K P)*he
  rw [hh]
  exact sub_neg.mpr ((mul_neg_of_neg_of_pos (neg_neg_of_pos (add_pos h.amplitude
    (mul_pos h.time h.active))) hk).trans (mul_pos (mul_pos h.time h.active) (zero_lt_one.trans hv)))
end Box
end Chambers.Sct.Rich