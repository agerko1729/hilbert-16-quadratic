import SkiesCoastArc261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Arc
open Chambers.Affine Trine Chart Wheel
variable {w:Data} (g:Arc w)
theorem bounded:∃t,∀s,g.y t≤g.y s:=by
  obtain ⟨a,ha⟩:=eventually_atBot.mp (g.early.eventually (eventually_gt_atTop (g.y 0)))
  obtain ⟨b,hb⟩:=eventually_atTop.mp (g.big.eventually (eventually_gt_atTop (g.y 0)))
  have hc:Continuous g.y:=continuous_iff_continuousAt.mpr fun t=>(g.dy t).continuousAt
  have h₀:(0:ℝ)∈Icc a b:=⟨le_of_not_ge (fun he=>(ha 0 he).false),le_of_not_ge (fun he=>(hb 0 he).false)⟩
  obtain ⟨t,_,ht⟩:=isCompact_Icc.exists_isMinOn ⟨0,h₀⟩ hc.continuousOn
  refine ⟨t,fun s=>?_⟩
  rcases le_total a s with hv|hv
  swap;exact (ht h₀).trans (ha _ hv).le
  rcases le_total s b with hu|hu
  · exact ht ⟨hv,hu⟩
  exact (ht h₀).trans (hb _ hu).le
def dip:=g.bounded.choose
theorem bottom (s:ℝ):g.y g.dip≤g.y s:=g.bounded.choose_spec s
theorem turn:g.v g.dip=0:=by
  have hm:IsLocalMin g.y g.dip:=.of_forall g.bottom
  exact (mul_eq_zero.mp (hm.hasDerivAt_eq_zero (g.dy g.dip))).resolve_left (g.inner g.dip).ne'
theorem unpeak {b c d:ℝ} (hb:b<c) (hc:c<d):g.y c≤g.y b ∨g.y c≤g.y d:=by
  by_contra! he
  obtain ⟨a,ha,hy⟩:=((eventually_lt_atBot b).and (g.early.eventually (eventually_gt_atTop (g.y b)))).exists
  obtain ⟨e,he',hz⟩:=((eventually_gt_atTop d).and (g.big.eventually (eventually_gt_atTop (g.y d)))).exists
  exact g.calm ⟨a,b,c,d,e,ha,hb,hc,he',hy,he.1,he.2,hz⟩
theorem rises:MonotoneOn g.y (Ioi g.dip):=by
  intro u hu t _ he
  rcases he.eq_or_lt with rfl|he
  · exact le_rfl
  exact (g.unpeak hu he).elim (fun h=>h.trans (g.bottom t)) id
theorem falls:AntitoneOn g.y (Iio g.dip):=by
  intro u _ t ht he
  rcases he.eq_or_lt with rfl|he
  · exact le_rfl
  exact (g.unpeak he ht).elim id (fun h=>h.trans (g.bottom u))
theorem not_flat {t:ℝ} (he:g.v t=0):deriv g.v t≠0:=by
  rw [(g.dv t).deriv,he,mul_zero,add_zero]
  exact mul_ne_zero (g.inner t).ne' (mul_ne_zero (g.active he) (g.pos t).ne')
theorem lift {t:ℝ} (ht:g.dip<t):0<g.v t:=by
  have hv (u:ℝ) (hu:g.dip<u):0≤g.v u:=by
    have he:=g.rises.derivWithin_nonneg (x:=u)
    rw [derivWithin_of_mem_nhds (Ioi_mem_nhds hu),(g.dy u).deriv] at he
    exact nonneg_of_mul_nonneg_right he (g.inner u)
  apply (hv t ht).lt_of_ne'
  intro hh
  have hm:IsLocalMin g.v t:=by
    filter_upwards [Ioi_mem_nhds ht] with u hu;rw [hh];exact hv u hu
  exact g.not_flat hh hm.deriv_eq_zero
theorem drop {t:ℝ} (ht:t<g.dip):g.v t<0:=by
  have hv (u:ℝ) (hu:u<g.dip):g.v u≤0:=by
    have he:=g.falls.derivWithin_nonpos (x:=u)
    rw [derivWithin_of_mem_nhds (Iio_mem_nhds hu),(g.dy u).deriv] at he
    exact nonpos_of_mul_nonpos_right he (g.inner u)
  apply (hv t ht).lt_of_ne
  intro hh
  have hm:IsLocalMax g.v t:=by
    filter_upwards [Iio_mem_nhds ht] with u hu;rw [hh];exact hv u hu
  exact g.not_flat hh hm.deriv_eq_zero
theorem swept:0<g.F g.dip:=by
  have hd:0<deriv g.v g.dip:=by
    by_contra! he
    have he:=he.lt_of_ne (g.not_flat g.turn)
    have ht:=eventually_nhdsWithin_sign_eq_of_deriv_neg he g.turn
    obtain ⟨s,hs,hi⟩:=((show ∀ᶠ s in 𝓝[>] g.dip,g.dip<s from self_mem_nhdsWithin).and
      (ht.filter_mono nhdsWithin_le_nhds)).exists
    rw [sign_pos (g.lift hs),sign_neg (sub_neg.mpr hs)] at hi;norm_num at hi
  rw [(g.dv _).deriv,g.turn,mul_zero,add_zero] at hd
  exact pos_of_mul_pos_left (pos_of_mul_pos_right hd (g.inner _).le) (g.pos _).le
end Chambers.Skies.Median.Coast.Arc