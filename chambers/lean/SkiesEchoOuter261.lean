import SkiesEchoSummit261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast
open Chambers.Affine Wheel Trine
variable {w z:Data} {s t:ℝ}
structure Outer (s:ℝ) (w:Data):Prop where
  h:w.Roots
  zero:Weak w
  south:test w<0
  sign:0<s*ell w
  few:Few w.f w.q
  safe:¬circuit w.f
  shear:w.m≠0
theorem Outer.lift (h:Outer s w):Lifted s w:=raised h.h (weak_turn h.h h.zero) (left_ne_zero_of_mul h.sign.ne')
  (by rw [h.zero,mul_zero]) (fun _=>right_ne_zero_of_mul h.sign.ne') h.few.1 h.safe
def OftenFew (s:ℝ) (w:Data):=∃ᶠt in 𝓝 (0:ℝ),0<s*t∧Few (atRate w t).f w.q
theorem same_sign {a b c:ℝ} (h:0<a*b) (g:0<a*c):0<b*c:=by
  apply pos_of_mul_pos_left _ (sq_nonneg a)
  nlinarith only [mul_pos h g]
theorem diff_sign {a b c:ℝ} (h:0<a*b) (g:a*c<0):b*c<0:=by
  apply neg_of_mul_neg_left _ (sq_nonneg a)
  nlinarith only [mul_neg_of_pos_of_neg h g]
theorem OftenFew.clean (h:OftenFew s w) (hr:w.Roots) (hz:Weak w) (hu:test w<0) (he:s*ell w<0):
    Hopf.Clean w.f w.q:=clear_of_few hr hz hu (h.mono fun t ht=>⟨diff_sign ht.1 he,ht.2⟩)
theorem OftenFew.present (h:OftenFew s w) (hr:w.Roots) (hz:Weak w) (he:0<s*ell w):
    ¬Hopf.Clean w.f w.q:=by
  intro hv
  obtain ⟨u,hu,hf⟩:=first_mul hr hz
  have ha:Hopf.first w.f w.q≠0:=by rw [hf];exact mul_ne_zero hu.ne' (right_ne_zero_of_mul he.ne')
  have hf':=hv.near (Hopf.cubic hv.zero hv.trace hv.positive ha)
  obtain ⟨t,⟨ht,hq⟩,hp⟩:=(h.and_eventually (((weak_limit hr hz).prodMk_nhds tendsto_const_nhds).eventually hf')).exists
  have hs:0<tr (atRate w t).f w.q*Hopf.first w.f w.q:=by
    apply pos_of_mul_pos_right _ hr.hC.le
    rw [←mul_assoc,at_rate hr,hf,mul_left_comm]
    exact mul_pos hu (same_sign ht he)
  have hk:=(hp (at_roots hr t).zn.2.1).1 hs
  obtain ⟨G,hG⟩:=encard_ne_zero.mp (hq.2.trans_ne one_ne_zero)
  have he:G∈(field (atRate w t).f).cycles:=hG.1
  rw [hk.2] at he;exact he
theorem OftenFew.outer (h:OftenFew s w) (hr:w.Roots) (hz:Weak w) (hu:test w<0)
    (he:0<s*ell w) (hm:w.m≠0) (hn:¬neutral w.f):Outer s w:=by
  obtain ⟨t,ht,hf⟩:=h.exists
  have hs:=unknotted hr hz hu (right_ne_zero_of_mul ht.ne') hf
  have hv:¬Void w:=fun hv=>h.present hr hz he (void_clean hr hz hv hs)
  unfold Void at hv;push Not at hv
  obtain ⟨G,hG⟩:=hv
  have hq:G∈(field w.f).nest w.q:=⟨Return.orbit_isolated hn hG,(field_eval _ _).trans hr.zn.2.1,wraps hr (weak_turn hr hz) _ hG⟩
  obtain ⟨t,ht,hh⟩:=(h.and_eventually (((weak_limit hr hz).prodMk_nhds tendsto_const_nhds).eventually (nest_lower' hn w.q))).exists
  exact ⟨hr,hz,hu,he,⟨hn,le_antisymm ((hh (at_roots hr t).zn.2.1).trans_eq ht.2.2)
    (one_le_encard_iff_nonempty.mpr ⟨G,hq⟩)⟩,hs,hm⟩
theorem often_few (h:Backing 1 s w) (hs:Through w):OftenFew s (atRate w 0):=by
  have hv:0<s*rate w:=by rw [rate,←h.1.h.tq,mul_left_comm];exact mul_pos h.1.h.hC h.2.2
  have hp:Tendsto (fun t:ℝ=>t*rate w) (𝓝[>] 0) (𝓝 0):=by
    simpa only [zero_mul] using ((show Continuous (fun t:ℝ=>t*rate w) by fun_prop).tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  intro hn
  obtain ⟨t,ht,hh⟩:=((show ∀ᶠt in 𝓝[>] (0:ℝ),t∈Ioc 0 1 from Ioc_mem_nhdsGT zero_lt_one).and (hp.eventually hn)).exists
  have hg:=(strong_join h hs ht).1
  apply hh;rw [reset,mul_left_comm]
  exact ⟨mul_pos ht.1 hv,nonneutral hg.reg,congrArg Prod.snd hg.size⟩
end Chambers.Skies.Median.Coast