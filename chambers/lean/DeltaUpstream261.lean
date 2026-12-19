import JettyBounds261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Jetty.Triangle
variable {v w:Space} {x y l u s b K:ℝ}
namespace Basis
variable (h:Basis v)
include h
theorem power (he:e v=0):∃s∈Ioo 0 1,2*H v<s ∧ 0<weight v s 0:=by
  obtain ⟨s,hs,ht⟩:=h.velocity he
  exact ⟨s,⟨by linarith only [hs.1,h.lo],hs.2⟩,hs.1,ht⟩
theorem short (hy:y≤1):edge v 1≤edge v y:=by
  have hv:0<N v:=zero_lt_one.trans h.size
  unfold edge
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (div_le_div_of_nonneg_right hy hv.le) _) h.base.1.le
theorem clear:0<edge v 1:=
  mul_pos h.base.1 (sub_pos.mpr ((div_lt_one (zero_lt_one.trans h.size)).mpr h.size))
theorem clearance:∃a>0,∀ᶠ w in 𝓝 v,∀ y≤(1:ℝ),a<edge w y:=by
  obtain ⟨a,h₁,h₂⟩:=exists_between h.clear
  have hu:ContinuousAt (fun w=>edge w 1) v:=
    h.rates.2.1.mul (continuousAt_const.sub (continuousAt_const.div h.rates.1 (zero_lt_one.trans h.size).ne'))
  exact ⟨a,h₁,(h.stable.and (hu.eventually_const_lt h₂)).mono fun _ h _ hy=>h.2.trans_le (h.1.short hy)⟩
theorem upstream (he:e v=0) (hr:0<r v):
    ∀ᶠ w in 𝓝 v,0<e w→ ∀ l u,¬Nonempty (Wing w l u):=by
  obtain ⟨s,hs,_,hw⟩:=h.power he
  obtain ⟨U,M,a,K,hg⟩:=h.draw he hs hw
  obtain ⟨c,hc,hc'⟩:=h.clearance
  have hu:=hg.self_of_nhds
  have hm:0<M+1:=by linarith only [hu.size]
  obtain ⟨d,hd,hd'⟩:=exists_between (lt_min zero_lt_one (div_pos (show 0<lag v from mul_pos hr h.time) hm))
  obtain ⟨h₁,h₂⟩:=lt_min_iff.mp hd'
  have ht:=h.rates.2.2.2.eventually_const_lt ((lt_div_iff₀ hm).mp h₂)
  filter_upwards [hg,hc',ht,uniform he hs hu.positive hd (lt_min hu.tol.1 hc)] with w hg hc ht hv he l u hi
  obtain ⟨i⟩:=hi
  have hr:0<lag w:=(mul_pos hd hm).trans ht
  have hu: -(a*d)≤lag w-d*(M+1):=(neg_nonpos.mpr (mul_pos hg.tol.1 hd).le).trans (sub_pos.mpr ht).le
  have hD:d*e w≤l+d*e w:=le_add_of_nonneg_left i.bot.le
  have hz:=hg.fits he i ⟨hd.le,h₁.le⟩ hd hu (fun _ ht=>(lt_min_iff.mp (hv he _ _ ht)).1)
    ⟨le_rfl,(i.small.trans i.top).le⟩ hD
  have hh:=abs_lt.mp (hz.trans_lt (lt_min_iff.mp (hv he _ _ hD)).2)
  have hn:i.X l<0:=i.low.trans_lt (div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hr he)) i.bot)
  linarith only [hn,hh.1,hc _ i.small.le]
end Basis
end Chambers.Jetty.Triangle