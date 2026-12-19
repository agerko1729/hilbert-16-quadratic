import HingeBreak261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
open Wheel (Guard RegularRim inner rim)
open Wheel.Wash (peg circle recenter)
open FourCycles Confinement One.Stable
variable {K G:Set Plane}
open Ascend (hits)
open Rock (D Switch)
open Ascend.Basin.Vale (passes passage)
variable {l a b u:ℝ}
open Ascend.Basin.Peak (tail tail_le)
variable {T s t:ℝ} {P:ℝ→Coeff}
structure Route (P:ℝ→Coeff) (T:ℝ):Prop where
  pos:0<T
  cont:Continuous P
  land:∀t∈Icc 0 T,Land (P t)
  strong:∀t∈Ioc 0 T,0<tr (P t) 0
  turn:∀s t,s<t→Wheel.Turns (P t) (P s)
  stop:¬Down (P T) 0

namespace Route
variable (h:Route P T)
include h
theorem start (hs:s∈Icc 0 T) (ha:Down (P s) 0):
    ∃t∈Ioo 0 T,Pair (P t) 0:=by
  let J: Set ℝ:=Icc 0 T∩{s|Down (P s) 0}
  have hr (t:ℝ) (ht:t∈J):∃u∈J,t<u:=by
    have hl:t<T:=ht.1.2.lt_of_ne (by rintro rfl;exact h.stop ht.2)
    have hk:∀ᶠu in 𝓝 t,Down (P u) 0:=(h.cont.tendsto t).eventually (Down.near ht.2 (h.land _ ht.1).axis.zero)
    obtain ⟨u,hu,hk⟩:=((hk.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hl)).exists
    exact ⟨u,⟨⟨ht.1.1.trans hk.1.le,hk.2.le⟩,hu⟩,hk.1⟩
  have hc:closure J⊆Icc 0 T:=closure_minimal inter_subset_left isClosed_Icc
  obtain ⟨v,hv,hm⟩:=(isCompact_Icc.of_isClosed_subset isClosed_closure hc).exists_isGreatest
    ⟨s,subset_closure (show s∈J from ⟨hs,ha⟩)⟩
  have hn (u:ℝ) (hu:u∈J):u<v:=by
    obtain ⟨r,hr,ht⟩:=hr _ hu;exact ht.trans_le (hm (subset_closure hr))
  have hd:¬Down (P v) 0:=fun hu=>lt_irrefl _ (hn _ ⟨hc hv,hu⟩)
  have hp:=hs.1.trans_lt (hn s ⟨hs,ha⟩)
  have hh:∃ᶠu in 𝓝 v,u∈J:=mem_closure_iff_frequently.mp hv
  have hs':∃ᶠg in 𝓝 (P v),Land g ∧ Down g 0:=(h.cont.tendsto v).frequently
    (hh.mono (fun t ht=>⟨h.land t ht.1,ht.2⟩))
  have hk:=(h.land v (hc hv)).exposes (h.strong v ⟨hp,(hc hv).2⟩) hs' hd
  obtain ⟨u,hu,ha,hk⟩:=(hh.and_eventually ((lt_mem_nhds hp).and ((h.cont.tendsto v).eventually hk))).exists
  exact ⟨_,⟨ha,(hn u hu).trans_le (hc hv).2⟩,hk (h.land _ hu.1) (h.strong _ ⟨ha,hu.1.2⟩) (h.turn _ _ (hn u hu))⟩

theorem interval (hs:s∈Icc 0 T) (ht:t∈Icc 0 T) (hh:0<tr (P s) 0)
    (hi:Pair (P s) 0) (hj:Pair (P t) 0)
    (hu:u∈Icc s t):Patch (P u):=by
  have hg:Guide (P s) 0:=(h.land _ hs).guide hh
  rcases hu.1.eq_or_lt with rfl|hst
  · exact hi.patch hg
  have hp:=hs.1.trans_lt hst
  have hk:u∈Icc 0 T:=⟨hp.le,hu.2.trans ht.2⟩
  have hku:=(h.land _ hk).guide (h.strong _ ⟨hp,hk.2⟩)
  rcases hu.2.eq_or_lt with rfl|hut
  · exact hj.patch hku
  have hkt:=(h.land _ ht).guide (h.strong _ ⟨hp.trans hut,ht.2⟩)
  obtain ⟨x,hx,_⟩:=hj.down.hit hkt.room.zero
  have hd:=tail_down hku hkt (h.land _ hk).hot.1 (h.land _ ht).hot.1 (h.turn _ _ hut) hx
  exact (terminal hg hku (h.land _ hs).hot.1 (h.land _ hk).hot.1 (h.turn _ _ hst) hi hd).patch hku
end Route

end Chambers.Hinge
