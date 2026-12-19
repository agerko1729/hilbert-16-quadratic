import PorticoPower261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Chart
variable (k:Chart f K) {z:ℝ→Plane} {u:ℝ→ℝ} (hz:History f K z u) (hl:Carrier f K)
variable {a b r:ℝ}
structure Roots (k:Chart f K) (a b:ℝ):Prop where
  add:a+b=k.B
  mul:a*b= -k.S
lemma roots:∃ a b:ℝ,0<a ∧ b<0 ∧ k.Roots a b:=by
  let D:=Real.sqrt (k.B^2+4*k.S)
  have h:=k.pos
  have hd:D^2=k.B^2+4*k.S:=Real.sq_sqrt (by positivity)
  have hj:0≤D:=Real.sqrt_nonneg _
  refine ⟨(k.B+D)/2,(k.B-D)/2,by nlinarith,by nlinarith,by ring,by nlinarith⟩
lemma Roots.symm {k:Chart f K} (h:k.Roots a b):k.Roots b a:=⟨(add_comm ..).trans h.add,(mul_comm ..).trans h.mul⟩
lemma Roots.ne {k:Chart f K} (h:k.Roots a b):a≠0:=left_ne_zero_of_mul (h.mul.trans_ne (neg_ne_zero.mpr k.pos.ne'))
def edge (a b:ℝ) (p:Plane):=b*k.J p+1/a
def gap (a b:ℝ) (p:Plane):=k.V p-k.edge a b p
lemma cedge:Continuous (k.edge a b):=(continuous_const.mul k.cJ).add continuous_const
lemma cgap:Continuous (k.gap a b):=k.cV.sub k.cedge
lemma balanced (h:k.Roots a b) (p:Plane):a*k.edge a b p=b*k.edge b a p:=by
  unfold edge;field_simp [h.ne,h.symm.ne]
include hz hl in
lemma rate (h:k.Roots a b) (t:ℝ):HasDerivAt (k.gap a b ∘ z)
    ((u t*a*(k.Y (z t)-1))*k.gap a b (z t)+u t*k.T*k.F (z t)) t:=by
  apply ((k.vrate hz hl t).fun_sub (((k.jrate hz hl t).const_mul b).add_const (1/a))).congr_deriv
  unfold gap edge
  rw [←h.add,show k.S= -(a*b) by rw [h.mul,neg_neg]]
  field_simp [h.ne];ring
include hl
lemma split (h:k.Roots a b):(∀p∈K,0<k.gap a b p) ∨ (∀p∈K,k.gap a b p<0):=by
  let L:=fun p=>k.T*k.gap a b p
  have hc:Continuous L:=continuous_const.mul k.cgap
  have ht:=same hl hc (by
    intro z u hz
    let A:=fun t=>u t*a*(k.Y (z t)-1)
    let B:=fun t=>u t*k.T^2*k.F (z t)
    have ha:Continuous A:=(hz.speed.mul continuous_const).mul ((k.cy.comp hz.cont).sub continuous_const)
    have hd (t:ℝ):HasDerivAt (L ∘ z) (A t*L (z t)+B t) t:=by
      apply ((k.rate hz hl h t).const_mul k.T).congr_deriv
      unfold A L B;ring
    have hu (t:ℝ):0<u t*k.T^2:=mul_pos (hz.pos _) (sq_pos_of_ne_zero k.activeT)
    refine ⟨Barrier.scale A,Barrier.scale_pos _,arrow ha hd (fun t=>mul_nonneg (hu t).le (k.fnon (k.upper hl _ (hz.path t)))) ?_⟩
    intro s t hs
    obtain ⟨r,hr,he⟩:=k.off hz hs
    exact ⟨r,hr,mul_pos (hu r) (k.fpos (k.upper hl _ (hz.path r)) he)⟩)
  rcases lt_or_gt_of_ne k.activeT with hj|hj
  · exact ht.elim (fun h=>.inr fun p hp=>neg_of_mul_pos_right (h p hp) hj.le) (fun h=>.inl fun p hp=>pos_of_mul_neg_right (h p hp) hj.le)
  exact ht.elim (fun h=>.inl fun p hp=>pos_of_mul_pos_right (h p hp) hj.le) (fun h=>.inr fun p hp=>neg_of_mul_neg_right (h p hp) hj.le)
lemma inside (h:k.Roots a b) (ha:0<a) (hb:b<0) (hp:p∈K):
    k.gap a b p<0 ∧ 0<k.gap b a p ∧ 0<k.edge a b p:=by
  have h₁:k.gap a b p<0:=by
    rcases k.split hl h with h|h
    · obtain ⟨q,hq,hx,hy⟩:=k.left
      have he:=h q hq
      rw [gap,edge,(k.at_one hy).2.1,(k.at_one hy).2.2] at he
      linarith only [he,hx,one_div_pos.mpr ha]
    exact h p hp
  have h₂:0<k.gap b a p:=by
    rcases k.split hl h.symm with h|h
    · exact h p hp
    obtain ⟨q,hq,hx,hy⟩:=k.right
    have he:=h q hq
    rw [gap,edge,(k.at_one hy).2.1,(k.at_one hy).2.2] at he
    linarith only [he,hx,one_div_neg.mpr hb]
  refine ⟨h₁,h₂,?_⟩
  by_contra! hh
  have hs:k.edge b a p<0:=((sub_pos.mp h₂).trans (sub_neg.mp h₁)).trans_le hh
  exact (mul_pos_of_neg_of_neg hb hs).not_ge ((k.balanced h p).symm.trans_le (mul_nonpos_of_nonneg_of_nonpos ha.le hh))
end Chart
end Chambers.Portico
