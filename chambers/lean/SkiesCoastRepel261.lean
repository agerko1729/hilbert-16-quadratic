import SkiesCoastStrict261
open Set
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Wheel Trine
variable {w:Data} {p:Pole w}
namespace Pole.Shore
variable (h:p.Shore)
include h
theorem smooth : ContDiff ℝ 3 (p.frame h.h).conjugacy.map:=by
  change ContDiff ℝ 3 (fun z=>act p.M z+p.off)
  unfold act;fun_prop
theorem ray_smooth : ContDiff ℝ 3 h.ray.change.map:=by
  change ContDiff ℝ 3 (fun z:Plane=>h.ray.matrix.apply z+0)
  unfold FourCycles.Perko.Mat.apply;fun_prop
theorem sign_test (he:0<p.σ*w.m) (ht:p.σ*tr w.f w.q<0) (hs:p.σ*tr w.f w.s≤0):
    Fence.Strict h.par.field (h.val w.q):=by
  apply h.row.strict (h.larger he) (h.zero h.h.zn.2.1) rfl
  · rw [h.rate,←mul_div_mul_left _ _ (left_ne_zero_of_mul h.clock.ne)]
    exact div_pos_of_neg_of_neg ht h.clock
  obtain ⟨u,hu,hv⟩:=h.beta
  rw [hv,neg_mul];exact mul_nonneg hu.le (neg_nonneg.mpr hs)
theorem strict (ho:p.σ= -1) (he:w.m<0) (ht:0<tr w.f w.q) (hs:0≤tr w.f w.s):
    Fence.Strict (field w.f) w.q:=by
  have hi:=h.sign_test (by simpa [ho] using he) (by simpa [ho] using ht) (by simpa [ho] using hs)
  have hg:0<h.T:=by simpa [ho] using h.clock
  have hb:Fence.Strict p.c.field p.center:=Fence.Strict.pull h.ray.change (inv_pos.mpr hg) h.ray_smooth hi
  unfold c at hb;rw [←Tests.spec] at hb
  exact Fence.Strict.pull (p.frame h.h).conjugacy zero_lt_one h.smooth hb
theorem expels (ho:p.σ=1) (he:0<w.m) (ht:tr w.f w.q<0) (hs:tr w.f w.s≤0):
    Sct.Expels (field w.f) w.q:=by
  have hi:=h.sign_test (by simpa [ho] using he) (by simpa [ho] using ht) (by simpa [ho] using hs)
  have hg:h.T<0:=by simpa [ho] using h.clock
  have ha:h.ray.change.scale<0:=inv_neg''.mpr hg
  have hb:Sct.Expels p.c.field p.center:=by
    intro G hG P x hP
    obtain ⟨Q,hQ,hh⟩:=h.ray.change.returnAt hP h.ray_smooth
    have hm:deriv Q x<1:=hi _ (FourCycles.Conjugacy.surrounds_map _ hG) _ _ hQ
    obtain ⟨_,hj⟩:=hh.resolve_left (fun hz=>ha.not_gt hz.1)
    obtain ⟨_,_,_,_,_,_,_,hv⟩:=hP.multiplier
    have hv':0<deriv P x:=by rw [hv];exact Real.exp_pos _
    simpa [hj] using mul_lt_mul_of_pos_left hm hv'
  unfold c at hb;rw [←Tests.spec] at hb
  exact Sct.Expels.pull (p.frame h.h).conjugacy zero_lt_one h.smooth hb
end Pole.Shore
namespace Coast
variable (h:w.Roots) {G:Set Plane}
include h
theorem high (ht:Turns w) (hd:0<(hi w).δ):∃p:Pole w,p.σ=1 ∧ p.Shore:=by
  obtain ⟨p,hp⟩:=choice h 1 (.inl rfl);exact ⟨p,hp,h,ht,.inl ⟨hp,hd⟩⟩
theorem low (ht:Turns w) (hd:(lo w).δ<0):∃p:Pole w,p.σ= -1 ∧ p.Shore:=by
  obtain ⟨p,hp⟩:=choice h (-1) (.inr rfl);exact ⟨p,hp,h,ht,.inr ⟨hp,hd⟩⟩
theorem seat_neg (ht:tr w.f w.q≤0) (hs:split w≤w.C):tr w.f w.s<0:=by
  apply neg_of_mul_neg_right _ h.posB.le
  rw [chase h]
  exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos h.hC.le ht)
    (mul_neg_of_pos_of_neg (mul_pos (rise_pos h) (posB h)) (sub_neg.mpr ((sub_nonpos.mpr hs).trans_lt (posB h))))
theorem sink (ht:tr w.f w.q<0) (hm:0<w.m):Sct.Expels (field w.f) w.q:=by
  intro G hs P x hP
  have hc:Binest.Circle w.f w.q G:=⟨hP.1,hs,h.zn.2.1⟩
  have hh:=(strong h ht hc).resolve_left (fun he=>hm.not_gt (m_neg h ht.le (h.hC.trans he.2.1)))
  have hf:=hc.focus;rw [Node.Focus,trace_jac,determinant_jac] at hf
  obtain ⟨p,hp,he⟩:=high h hf hh.2.2.2
  exact he.expels hp hm ht (seat_neg h ht.le hh.2.1.le).le _ hs _ _ hP
end Coast
end Chambers.Skies.Median