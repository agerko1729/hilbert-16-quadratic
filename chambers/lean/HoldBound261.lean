import HoldCanon261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold
open Cut Wheel Chambers.Affine
open Strand.March (go)
variable {P:Base} {r m b c:ℝ} {f:Coeff} {x:Plane}
theorem between (ha:0<P.a) (hb:0<P.a+P.d*m-m^2):lo P<m ∧ m<hi P:=by
  obtain ⟨_,_,hl,hu,he,hf⟩:=colors ha
  have ht:0<(m-lo P)*(hi P-m):=by
    rw [show (m-lo P)*(hi P-m)=P.a+P.d*m-m^2 by linear_combination m*he-hf];exact hb
  rcases mul_pos_iff.mp ht with hh|hh
  · exact ⟨sub_pos.mp hh.1,sub_pos.mp hh.2⟩
  linarith only [hl,hu,hh.1,hh.2]
theorem Stop.center (h:Stop f P r):lo P<r ∧ r<hi P:=by
  apply between h.height;have he:=h.gate;unfold Rich.cap Rich.L at he;linarith only [he]
theorem Stop.air (h:Stop f P r) (ht:P.first<0):Air P:=by
  refine ⟨h.high,ht,h.height,h.time,?_⟩
  intro p hp he
  apply Rich.axis_zero he
  by_contra hn
  have hh:=h.other h.gate p he hn
  have hw:Rich.Z r p≤1:=hp.weak h.center.1 h.center.2
  have hc:=h.gate;unfold Rich.cap at hc
  linarith only [hc,hh,mul_le_mul_of_nonneg_left hw h.axis_pos.le]
theorem Air.divided (h:Air P) (hb:b<0) (hc:c≠0)
    (hs:∀q∈sky P,Rich.Z m q=b → c*Rich.Z m (vel P.W q)<0) (hp:x∈sky P):b<Rich.Z m x:=by
  by_contra! hn
  have hd:Continuous (Rich.Z m):=by unfold Rich.Z;fun_prop
  let A:=sky P∩{y|Rich.Z m y≤b}
  have ha:IsCompact A:=(sky_compact h.high).inter_right (isClosed_le hd continuous_const)
  let H:=fun q:Plane=>c*q.2/Rich.Z m q
  have hh:ContinuousOn H A:=(continuous_const.mul continuous_snd).continuousOn.div hd.continuousOn
    (fun _ hq=>(hq.2.trans_lt hb).ne)
  obtain ⟨q,⟨hq,he⟩,hm⟩:=ha.exists_isMaxOn ⟨x,hp,hn⟩ hh
  change Rich.Z m q≤b at he
  have hne:q≠(1,0):=by rintro rfl;simp [Rich.Z] at he;linarith only [he,hb]
  have ht:=sky_spin hq h.apart (h.ne hq) hne
  let a:=Strand.March.rate q
  have ha:0<a:=by simpa [a,Strand.March.rate] using Strand.March.positive P.W q 0
  let z:=fun t=>go P.W q (c*t)
  have hz:z 0=q:=by simp [z]
  have hx:HasDerivAt z ((c*a) • vel P.W q) 0:=by
    have h₁:=Strand.March.ode P.W q (c*0)
    have h₂:HasDerivAt (fun t:ℝ=>c*t) c 0:=by simpa using (hasDerivAt_id' (0:ℝ)).const_mul c
    simpa [z,a,Function.comp_def,smul_smul] using h₁.scomp 0 h₂
  have h₁:HasDerivAt (fun t=>(z t).1) (c*a*(vel P.W q).1) 0:=hx.fst
  have h₂:HasDerivAt (fun t=>(z t).2) (c*a*(vel P.W q).2) 0:=hx.snd
  have hu:HasDerivAt (fun t=>Rich.Z m (z t)) (c*a*Rich.Z m (vel P.W q)) 0:=by
    apply (h₁.sub (h₂.const_mul m)).congr_deriv
    simp [Rich.Z];ring
  have hv:HasDerivAt (fun t=>H (z t)) (c^2*a*spin P.W q/(Rich.Z m q)^2) 0:=by
    apply ((h₂.const_mul c).div hu (show Rich.Z m (z 0)≠0 by rw [hz];exact (he.trans_lt hb).ne)).congr_deriv
    simp [hz,Rich.Z,spin,wedge];ring
  have hH:=improves hv (div_pos (mul_pos (mul_pos (sq_pos_of_ne_zero hc) ha) ht) (sq_pos_of_ne_zero (he.trans_lt hb).ne))
  have hw:∀ᶠ t in 𝓝[>] (0:ℝ),Rich.Z m (z t)≤b:=by
    rcases he.lt_or_eq with he|he
    · exact ((hu.continuousAt.eventually_lt_const (by simpa [hz] using he)).filter_mono nhdsWithin_le_nhds).mono fun _ ht=>ht.le
    have hi:0< -(c*a*Rich.Z m (vel P.W q)):=by nlinarith only [mul_neg_of_pos_of_neg ha (hs _ hq he)]
    filter_upwards [improves hu.neg hi] with t ht
    simp only [Pi.neg_apply,hz,he,neg_lt_neg_iff] at ht;exact ht.le
  obtain ⟨t,h₁,h₂⟩:=(hH.and hw).exists
  rw [hz] at h₁
  exact h₁.not_ge (hm ⟨follow hq (c*t),h₂⟩)
end Chambers.Sct.Hold