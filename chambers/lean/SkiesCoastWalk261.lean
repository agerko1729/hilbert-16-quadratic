import SkiesCoastCarry261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast
open Chambers.Affine Trine Chart Wheel
variable {w:Data} {s t:ℝ}

theorem Tame.settles (hv:Tame w) (h:w.Roots) (ht:Turns w) (hn:tr w.f w.q≠0)
    (hh:¬circuit w.f) (hf:Tests.Forced w.f w.q) : ¬neutral w.f:=by
  have he:=hv.2
  unfold Sct.Stable at he
  rw [Perturb.coefficients_field] at he
  have hr:=wraps h ht
  exact (he (hf.robust (affine_good h ht hn) h.chart.infty.1 hh hr)).no_neutral hr

def route (w:Data) (t:ℝ):=atRate w (t*rate w)
theorem route_full : route w 1=w:=by rw [route,one_mul,rt_self]
theorem route_nil : route w 0=atRate w 0:=by rw [route,zero_mul]
theorem smooth (w:Data) (t:ℝ):Data.Smooth (route w) t:=by
  constructor <;>unfold route atRate Data.skew <;>fun_prop
theorem value (h:w.Roots) (t:ℝ):tr (route w t).f (route w t).q=t*tr w.f w.q:=by
  apply mul_left_cancel₀ h.hC.ne'
  change w.C*tr (atRate w (t*rate w)).f w.q=_
  rw [at_rate h,mul_left_comm,h.tq];rfl
theorem turns (h:w.Roots) (ht:Turns w) (hx:t∈Icc (0:ℝ) 1):Turns (route w t):=by
  unfold Turns
  rw [value h,mul_pow,route,at_det h]
  exact (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith only [hx.1,hx.2])).trans_lt ht

variable (h:Branch (-1) s w)
include h
theorem avoids (ht:t∈Ico (0:ℝ) 1):¬circuit (route w t).f:=by
  have hu:test w<0:=by linarith only [h.2.1]
  have hv:=turns h.1.h (h.1.turns one_pos) ⟨ht.1,ht.2.le⟩
  have hn:(sizes w.f w.q).2=1:=congrArg Prod.snd h.1.size
  rcases lt_or_gt_of_ne h.1.trace with hs|hs
  · have hp:rate w<0:=h.1.h.tq.symm.trans_lt (mul_neg_of_pos_of_neg h.1.h.hC hs)
    exact sink_avoids h.1.h hu (by simpa using mul_lt_mul_of_neg_right ht.2 hp) hv h.1.reg hn hs
  have hp:0<rate w:=(mul_pos h.1.h.hC hs).trans_eq h.1.h.tq
  exact source_avoids h.1.h hu (by simpa using mul_lt_mul_of_pos_right ht.2 hp) hv h.1.reg hn hs

theorem carries (ht:t∈Ioo (0:ℝ) 1):Tests.Forced (route w t).f (route w t).q:=by
  have ha:rate w≠0:=h.1.h.tq.symm.trans_ne (mul_ne_zero h.1.h.hC.ne' h.1.trace)
  have hn:(sizes w.f w.q).2=1:=congrArg Prod.snd h.1.size
  have hh:=mul_self_pos.mpr ha
  exact forced_toward h.1.h h.1.reg (hn.trans_ne one_ne_zero)
    (by rw [mul_assoc];exact mul_pos ht.1 hh) (by linarith only [mul_pos (sub_pos.mpr ht.2) hh])

theorem secured (ht:t∈Ioo (0:ℝ) 1) (he:¬neutral (route w t).f ∨ Tame (route w t)):(route w t).f∈U:=by
  have hv:=turns h.1.h (h.1.turns one_pos) ⟨ht.1.le,ht.2.le⟩
  have hh:=avoids h ⟨ht.1.le,ht.2⟩
  have hr:(route w t).Roots:=at_roots h.1.h _
  have hn:tr (route w t).f (route w t).q≠0:=by rw [value h.1.h];exact mul_ne_zero ht.1.ne' h.1.trace
  have ha:=affine_good hr hv hn
  have hi:=hr.chart.infty.1
  have hs:¬neutral (route w t).f:=he.elim id (fun he=>he.settles hr hv hn hh (carries h ht))
  exact (regular_iff _).mpr (by rintro (h|h|h|h) <;>contradiction)
end Chambers.Skies.Median.Coast