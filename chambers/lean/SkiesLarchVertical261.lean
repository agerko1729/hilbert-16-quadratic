import SkiesLarchChain261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Larch
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)

open Trine Coast
variable {w u:Data} {V:ℝ→Deck} {F:ℝ→Patch} {T s:ℝ}
theorem earlier (h:Outer (-1) w):∀ᶠs in 𝓝 (0:ℝ),s<0→Ready (atRate w s)→Hub 1 (atRate w s):=by
  have hr:=weak_turn h.h h.zero
  have ht:Hopf.SimpleMark w.f w.q:=⟨h.h.zn.2.1,h.h.marked.2.1.2,h.zero,h.h.regular_roots,h.h.chart.infty.1,h.safe,h.few.1,
    fun x hx hd he=>weak_unique h.h hr _ ⟨hx,hd,he⟩⟩
  obtain ⟨u,hu,he⟩:=first_mul h.h h.zero
  have hn:Hopf.first w.f w.q≠0:=he.trans_ne (mul_ne_zero hu.ne' (right_ne_zero_of_mul h.sign.ne'))
  obtain ⟨R,hR,hp⟩:=Hopf.cubic ht.zero ht.trace ht.positive hn
  have hh:(field w.f).cycles.encard=1:=by
    rw [show (field w.f).cycles=(field w.f).nest w.q by
      ext G;exact ⟨fun hG=>⟨hG,(field_eval ..).trans ht.zero,wraps h.h hr _ hG.1⟩,fun h=>h.1⟩]
    exact h.few.2
  have hv:Tendsto (fun s=>((atRate w s).f,w.q)) (𝓝 0) (𝓝 (w.f,w.q)):=(weak_limit h.h h.zero).prodMk_nhds tendsto_const_nhds
  filter_upwards [hv.eventually (hp R hR),hv.eventually (ht.upper hR),hv.eventually (nest_lower' ht.hyperbolic w.q)] with t hz hv hk hs hl
  have hx:=at_roots h.h t
  have hs:0<tr (atRate w t).f w.q*Hopf.first w.f w.q:=by
    rw [he];exact mul_pos_of_neg_of_neg (at_neg h.h hs) (mul_neg_of_pos_of_neg hu (by simpa using h.sign))
  have hi:=hv.1
  rw [(hz hx.zn.2.1).1 hs,encard_empty,add_zero,hh] at hi
  have hd:=h.few.2.ge.trans (hk hx.zn.2.1)
  have hg:=encard_mono (show (field (atRate w t).f).nest w.q⊆(field (atRate w t).f).cycles from fun _ h=>h.1)
  exact ⟨hx,hl.2.2,Prod.ext (le_antisymm hi (hd.trans hg)) (le_antisymm (hg.trans hi) hd)⟩
theorem vertical (h:w.Roots) (ht:Weak w) (hl:Lifted (-1) w)
    (hv:∀ᶠs in 𝓝 (0:ℝ),s<0→Ready (atRate w s)):
    ∀ᶠs in 𝓝[<] (0:ℝ),Lane (-1) (atRate w s) w:=by
  obtain ⟨a,ha,hh⟩:=mem_nhdsLT_iff_exists_Ioo_subset.mp (hv.filter_mono (nhdsWithin_le_nhds (s:=Iio 0)))
  filter_upwards [Ioo_mem_nhdsLT (show a<0 from ha)] with s hs
  have he(t)(ht':t∈Icc s 0):Lifted (-1) (atRate w t):=by
    rcases ht'.2.eq_or_lt with rfl|hg
    · rwa [weak_zero h ht]
    exact (hh ⟨hs.1.trans_le ht'.1,hg⟩ hg).2.1
  have hr:=Median.arc hs.2.le (fun t _=>rt_smooth w t) (fun t _=>at_roots h t) he
  rwa [weak_zero h ht] at hr
theorem Chain.crosses (h:Chain V F T) (hw:(V 0).Placed (form (F 0)) w) (ho:Outer (-1) w)
    (hu:(V T).Placed (form (F T)) u) (he:0<ell u):Wave.Echo.Summit w:=by
  have hc:=h.compares hw hu
  have hf:OftenFew (-1) u:=by
    have hx:∀ᶠt in 𝓝[<] (0:ℝ),0<(-1)*t∧Few (atRate u t).f u.q:=by
      filter_upwards [self_mem_nhdsWithin,hc.filter_mono nhdsWithin_le_nhds,
        (earlier ho).filter_mono nhdsWithin_le_nhds] with t ht hc hd
      obtain ⟨hg,hh,hj⟩:=hc ht
      have hz:=(hd ht hg).via (at_roots hu.h t) hh.1 (hj.joins hg.2.2 hh.2.2)
      exact ⟨mul_pos_of_neg_of_neg neg_one_lt_zero ht,nonneutral hz.reg,congrArg Prod.snd hz.size⟩
    exact hx.frequently.filter_mono nhdsWithin_le_nhds
  have hz:=hf.clean hu.h hu.weak hu.south (mul_neg_of_neg_of_pos neg_one_lt_zero he)
  have hh:=Wave.Echo.clear_summit hu.h hu.south.le he hz
  have ha:=vertical hw.h hw.weak ho.lift (hc.mono (fun _ hc ht=>(hc ht).1))
  have hb:=vertical hu.h hu.weak (lift_clean hu.h neg_one_lt_zero.ne he.ne' hz) (hc.mono fun _ hc ht=>(hc ht).2.1)
  obtain ⟨t,ht,hc,ha,hb⟩:=((show ∀ᶠt in 𝓝[<] (0:ℝ),t<0 from self_mem_nhdsWithin).and
    ((hc.filter_mono nhdsWithin_le_nhds).and (ha.and hb))).exists
  exact hh.prepend ((ha.symm.trans (hc ht).2.2).trans hb)
end Chambers.Skies.Median.Haven.Larch