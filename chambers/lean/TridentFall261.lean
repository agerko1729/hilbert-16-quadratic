import TridentRim261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Trident.Edge
open Wheel
open Wheel.Hyperbola (vertical axes)
variable {f:Coeff} {K:Set Plane} {m d e:ℝ}

namespace Boundary
variable (h:Boundary f K m) (u:d^2=1) (he:e^2=1)
include he
theorem falls {a b:ℝ} (ha:0≤a) (hb:a<b) (hh:0<m+d*h.R u e a):h.R u e b<h.R u e a:=by
  have descent {x:ℝ} (hx:x∈Ico a b) (hp:h.R u e x≤h.R u e a):
      ∃ t∈Icc a b,h.R u e t<h.R u e x:=by
    have hl:0<m+d*h.R u e x:=by
      rcases le_total 0 d with hd|hd
      · linarith only [h.pos,mul_nonneg hd (h.rp u e x).le]
      linarith only [hh,mul_le_mul_of_nonpos_left hp hd]
    have hu:∀ᶠ t in 𝓝 x,0<m+d*h.R u e t:=
      (continuousAt_const.add (continuousAt_const.mul (h.cont u e).continuousAt)).eventually_const_lt hl
    obtain ⟨r,s,hrs,hsub⟩:=mem_nhds_iff_exists_Ioo_subset.mp hu
    obtain ⟨t,ht,ht'⟩:=exists_between (lt_min hx.2 hrs.2)
    have H:StrictAntiOn (h.R u e) (Icc x t):=by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (h.cont u e).continuousOn
      rw [interior_Icc];intro y hy
      exact h.rate u he ((ha.trans hx.1).trans_lt hy.1) (hsub ⟨hrs.1.trans hy.1,hy.2.trans (lt_min_iff.mp ht').2⟩)
    exact ⟨t,⟨hx.1.trans ht.le,(lt_min_iff.mp ht').1.le⟩,H ⟨le_rfl,ht.le⟩ ⟨ht.le,le_rfl⟩ ht⟩
  obtain ⟨r,hr,hmin⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hb.le) (h.cont u e).continuousOn
  rcases hr.2.eq_or_lt with rfl|hs
  · obtain ⟨t,ht,he'⟩:=descent ⟨le_rfl,hb⟩ le_rfl
    exact (hmin ht).trans_lt he'
  obtain ⟨t,ht,he'⟩:=descent ⟨hr.1,hs⟩ (hmin (left_mem_Icc.mpr hb.le))
  exact (he'.not_ge (hmin ht)).elim
theorem hit {t:ℝ} (ht:0<t) (hu:t≤h.R u e 0):∃ b,0≤b ∧ h.R u e b=t:=by
  obtain ⟨r,hr,s,hs,h₁,h₂⟩:=(vertical d u).tiny h.toGuard ht 0
  have hh: (-d*e)^2=1:=by rw [mul_pow,neg_sq,u,he,mul_one]
  have hh': -d*e=1 ∨ -d*e= -1:=sq_eq_one_iff.mp hh
  have hv:∃ b>0,h.R u e b≤t:=by
    rcases hh' with hg|hg
    · exact ⟨s,hs,by simpa only [R,hg,one_mul] using h₂.le⟩
    exact ⟨-r,neg_pos.mpr hr,by simpa only [R,hg,neg_one_mul,neg_neg] using h₁.le⟩
  obtain ⟨b,hb,hv⟩:=hv
  obtain ⟨a,ha,h'⟩:=intermediate_value_Icc' hb.le (h.cont u e).continuousOn ⟨hv,hu⟩
  exact ⟨a,ha.1,h'⟩
end Boundary
end Chambers.Trident.Edge