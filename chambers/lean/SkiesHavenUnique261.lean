import SkiesHavenArrival261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Gust
open Chambers.Affine Trine Chart Wheel
variable {w z:Data} {d u t:ℝ} {f:Coeff}

theorem weak_positive (h:w.Roots) (ht:Weak w) (hu:test w<0) (hm:w.m<0)
    (he:0<ell w):Fence.Strict (field w.f) w.q:=by
  by_contra hn
  obtain ⟨p,hh,ho,hp⟩:=weak_bay h ht hu hm hn
  obtain ⟨u,hu,hv⟩:=hh.order_sign ho ht
  have hj:Ascend.Basin.Mark hh.par:=⟨hp,(hh.position ht).1⟩
  exact (hv.trans_lt (mul_neg_of_neg_of_pos (neg_neg_of_pos hu) he)).not_ge hj.nonneg
theorem heated_cycle (h:w.Roots) (ht:Weak w) (hu:test w<0) (hm:w.m<0)
    (he:0<ell w) (ha:Wake w):Few w.f w.q:=by
  have hn:=weak_positive h ht hu hm he
  have hs:=wraps h (weak_turn h ht)
  have hv:¬neutral w.f:=hn.clean.no_neutral hs
  obtain ⟨G,hG⟩:=ha
  apply few_of h (s:= -1) ⟨G,Return.orbit_isolated hv hG.orbit,(field_eval _ _).trans hG.zero,hG.around⟩
    (by norm_num)
  exact fun G P x hP=>mul_pos_of_neg_of_neg neg_one_lt_zero (sub_neg.mpr (hn _ (hs _ hP.1) _ _ hP))
end Chambers.Skies.Median.Coast.Gust