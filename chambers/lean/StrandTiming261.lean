import StrandShore261

/-! Continuity of the first exit time
    at a transverse lower crossing. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Strand.March
open Chambers.Lift
namespace Strip
variable {x m:Plane} {s:Strip} {f:Coeff} {t:ℝ}
theorem Pass.later (h:Pass s f x) (hv:(vel f (s.shore f x)).2<0) (ht:s.stop f x<t):
    ∃ u∈Ioo (s.stop f x) t,(go f x u).2<s.low:=by
  by_contra! he
  let y(u:ℝ):=(go f x u).2
  have hm:IsLocalMin y (s.stop f x):=by
    filter_upwards [Ioo_mem_nhds h.pos ht] with u hu
    change (s.shore f x).2≤(go f x u).2
    rw [h.level]
    rcases le_or_gt u (s.stop f x) with hh|hh
    · exact (h.all u ⟨hu.1.le,hh⟩).1.1
    exact he _ ⟨hh,hu.2⟩
  have hd:HasDerivAt y (rate (s.shore f x)*(vel f (s.shore f x)).2) (s.stop f x):=(ode ..).snd
  exact (mul_neg_of_pos_of_neg (Wheel.up_pos _) hv).ne (hd.deriv.symm.trans hm.deriv_eq_zero)
theorem Sound.smooth_stop (h:Sound s f) (hx:x∈s.inside) (he:(vel f (s.shore f x)).2<0):
    ContinuousAt (s.stop f) x:=by
  have hh:=h.pass hx
  have hc:Continuous (fun w:Plane×ℝ=>go f w.1 w.2):=
    regular.comp (f:=fun w:Plane×ℝ=>((f,w.1),w.2)) ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hp:∀ᶠ y in 𝓝 x,∀ t∈Icc 0 a,go f y t∈s.inside:=by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro t ht;exact hc.continuousAt.eventually_mem (h.open_inside.mem_nhds (before ⟨ht.1,ht.2.trans_lt ha⟩))
    filter_upwards [h.open_inside.mem_nhds hx,hp] with y hy he
    have hk:=h.pass hy
    by_contra! ht
    exact (he _ ⟨hk.pos.le,ht⟩).1.1.ne' hk.level
  intro a ha
  obtain ⟨t,ht,h₀⟩:=hh.later he ha
  filter_upwards [(moving_point f t).snd.continuousAt.eventually_lt_const h₀] with y hy
  exact (earliest (hh.pos.trans ht.1).le (fun he=>hy.not_gt he.1.1)).trans_lt ht.2
theorem Sound.smooth_shore (h:Sound s f) (hx:x∈s.inside) (he:(vel f (s.shore f x)).2<0):
    ContinuousAt (s.shore f) x:=by
  exact regular.continuousAt.comp (f:=fun y:Plane=>((f,y),s.stop f y)) (x:=x)
    ((continuousAt_const.prodMk continuousAt_id).prodMk (h.smooth_stop hx he))
theorem slow (hm:vel f m=0) {b:ℝ} (hb:b<m.2) (T:ℝ):
    ∀ᶠ w:Coeff×Plane in 𝓝 (f,m),∀ s:Strip,s.low=b → Pass s w.1 w.2 → T<s.stop w.1 w.2:=by
  have he:∀ᶠ w:Coeff×Plane in 𝓝 (f,m),∀ t∈Icc 0 T,b<(go w.1 w.2 t).2:=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    have h:b<(go f m t).2:=by simpa only [go,fixed hm,affine_up] using hb
    exact regular.snd.continuousAt.eventually_const_lt h
  filter_upwards [he] with w he s hh hs
  by_contra! h
  exact (he _ ⟨hs.pos.le,h⟩).ne' (hs.level.trans hh)
end Strip
end Chambers.Strand.March