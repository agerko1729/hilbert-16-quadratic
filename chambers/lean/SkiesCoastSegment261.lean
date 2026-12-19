import SkiesCoastTwins261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast
open Chambers.Affine Trine Chart Wheel
variable {w z:Data} {u t:ℝ}
theorem smooth_rate {F:ℝ→Data} (h:Data.Smooth F t):ContinuousAt (fun u=>rate (F u)) t:=by
  rcases h with ⟨hk,ha,hb,hC,hv,hd⟩;unfold rate Data.U₁ Data.N;fun_prop
theorem signed_root (h:w.Roots) (ht:0<rate w*w.m):tr w.f w.q≠0:=
  right_ne_zero_of_mul (h.tq.trans_ne (left_ne_zero_of_mul ht.ne'))
theorem cleared (h:w.Roots) (ht:Turns w) (hv:tr w.f w.q≠0) (hn:¬neutral w.f) (hc:¬circuit w.f):w.f∈U:=by
  have ha:=affine_good h ht hv
  have hi:=h.chart.infty.1
  exact (regular_iff _).mpr (by rintro (h|h|h|h) <;>contradiction)
theorem route_rate (w:Data) (t:ℝ):rate (route w t)=t*rate w:=rt _ _
theorem rises (hw:rate w≠0) (ht:0<t) (he:t<u):0<(u*rate w-rate (route w t))*rate (route w t):=by
  rw [route_rate,←sub_mul,mul_mul_mul_comm]
  exact mul_pos (mul_pos (sub_pos.mpr he) ht) (mul_self_pos.mpr hw)
theorem march (ht:0<t) (he:t≤u) (hm:0<rate (route w t)*(route w t).m):0<rate (route w u)*(route w u).m:=by
  rw [route_rate,route_m,mul_assoc] at hm ⊢
  apply mul_pos (ht.trans_le he)
  exact (pos_of_mul_pos_right hm ht.le).trans_le (by linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (rate w))])

namespace Twins
variable (h:Twins w)
include h
theorem near {F:ℝ→Data} (hh:Data.Smooth F t) (he:F t=w):∀ᶠ u in 𝓝 t,(F u).Roots→Twins (F u):=by
  subst w
  have hg:=((hh.ct h.h).fst).prodMk (smooth_q hh h.h)
  have hs:1<(sizes (F t).f (F t).q).2:=by rw [h.size];norm_num
  filter_upwards [hg.eventually (nest_lower' h.nonneutral _),((smooth_rate hh).mul (smooth_m hh)).eventually_const_lt h.ht,
    (open_test hh).eventually_lt_const h.hu] with u hn ht hv hr
  exact Twins.of_count hr hv ht (hs.trans_le (hn hr.zn.2.1))
theorem safe:¬circuit w.f:=by
  have hp:∀ᶠ t in 𝓝[<] (1:ℝ),t∈Ioo (0:ℝ) 1:=Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨t,ht,hh⟩:=(hp.and ((h.near (smooth w 1) route_full).filter_mono nhdsWithin_le_nhds)).exists
  have ht':=rises (left_ne_zero_of_mul h.ht.ne') ht.1 ht.2
  have hv:atRate (route w t) (1*rate w)=w:=by rw [route,reset,one_mul,rt_self]
  have hg:=(hh (at_roots h.h _)).avoids ht' (by rw [hv];exact h.turns)
  rwa [hv] at hg
theorem regular:w.f∈U:=cleared h.h h.turns h.trace h.nonneutral h.safe
theorem hub:Hub 2 w:=⟨h.h,h.regular,h.size⟩
theorem segment (ht:t∈Ioc (0:ℝ) 1) (hv:Twins (route w t)) (hu:u∈Icc t 1):(route w u).f∈U:=by
  rcases hu.2.eq_or_lt with rfl|hr
  · rw [route_full];exact h.regular
  rcases hu.1.eq_or_lt with he|he
  · rw [←he];exact hv.regular
  have hu:=ht.1.trans he
  have hU:(route w u).Roots:=at_roots h.h _
  have hm:=march ht.1 he.le hv.ht
  have ha:=Coast.turns h.h h.turns ⟨hu.le,hr.le⟩
  have hh:=rises (left_ne_zero_of_mul h.ht.ne') ht.1 he
  have hw:atRate (route w t) (u*rate w)=route w u:=reset _ _ _
  have hc:¬circuit (route w u).f:=hw ▸ hv.avoids hh (hw.symm ▸ ha)
  have hn:=signed_root hU hm
  apply cleared hU ha hn _ hc
  apply (Tame.matches hU hm).settles hU ha hn hc
  have hb:=mul_self_pos.mpr (left_ne_zero_of_mul h.ht.ne')
  exact forced_toward h.h h.regular (by rw [h.size];norm_num)
    (by rw [mul_assoc];exact mul_pos hu hb) (by linarith only [mul_pos (sub_pos.mpr hr) hb])
end Twins
end Chambers.Skies.Median.Coast