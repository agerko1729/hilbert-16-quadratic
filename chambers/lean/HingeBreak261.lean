import HingeDock261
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
theorem closure_low (h:∃ᶠg in 𝓝 f,Land g ∧ Down g 0):Nonempty (Fleet f):=by
  obtain ⟨v,hv,ht⟩:=mem_closure_iff_seq_limit.mp (mem_closure_iff_frequently.mpr h)
  have ha:∀i,Land (v i) ∧ Down (v i) 0:=hv
  have hh (i):∃x G,Low (v i) x G:=by
    obtain ⟨x,hx,hd⟩:=(ha i).2.hit (ha i).1.room.zero
    exact ⟨x,low (ha i).1.room.zero hx hd⟩
  choose x G hg using hh
  exact ⟨v,ht.mono_left tail_le,x,G,fun i=>(ha i).1,hg⟩
theorem Land.incoming (h:Land f) (ht:0<tr f 0) (hs:∃ᶠg in 𝓝 f,Land g ∧ Down g 0):
    ∃x,x∈hits (field f) 0:=by
  obtain ⟨w⟩:=closure_low hs
  rcases w.reaches h with hh|⟨x,G,_,hh⟩
  · exact (ht.ne' hh.2).elim
  exact ⟨x,hh.hit⟩
theorem Guide.end_pos (h:Guide f 0) (hn:¬Down f 0) (hx:x∈hits (field f) 0):
    ∃b,x<b ∧ Rays f 0 x b ∧ 0<gap f 0 b:=by
  have ha:∀ᶠy in 𝓝 x,HasRay (field f) 0 y:=
    (continuousAt_const.prodMk continuousAt_id).eventually (passes h.good.1 hx.1).2
  obtain ⟨l,r,hr,hb⟩:=mem_nhds_iff_exists_Ioo_subset.mp ha
  have hh:=h.upto hx
  have ht:=Ascend.isolated h.good ((field_trace ..).trans_ne h.hs.2.1.ne') hx.1.pos hh
  obtain ⟨b,hk,hu⟩:=((ht.filter_mono (nhdsGT_le_nhdsNE _)).and (Ioo_mem_nhdsGT hr.2)).exists
  have hc:Rays f 0 x b:=fun y hy=>hb ⟨hr.1.trans_le hy.1,hy.2.trans_lt hu.2⟩
  refine ⟨b,hu.1,hc,?_⟩
  rcases lt_or_gt_of_ne hk with hs|hs
  · have hp:∀y∈Ioc 0 b,HasRay (field f) 0 y:=by
      intro y hy
      rcases le_total y x with hj|hj
      · exact hh _ ⟨hy.1,hj⟩
      exact hc _ ⟨hj,hy.2⟩
    obtain ⟨a,h⟩:=h.falls (hx.1.pos.trans hu.1) hs hp
    exact (hn ⟨a,b,h⟩).elim
  exact hs
theorem Land.exposes (h:Land f) (ht:0<tr f 0) (hs:∃ᶠg in 𝓝 f,Land g ∧ Down g 0) (hn:¬Down f 0):
    ∀ᶠ g in 𝓝 f,Land g → 0<tr g 0 → Wheel.Turns f g → Pair g 0:=by
  obtain ⟨x,hx⟩:=h.incoming ht hs
  obtain ⟨b,hb,hr,hp⟩:=(h.guide ht).end_pos hn hx
  have he:ContinuousAt (fun g:Coeff=>(g,(0:Plane))) f:=by fun_prop
  filter_upwards [he.eventually (hr.near h.room.zero),
    he.eventually ((cont_gap h.room.zero (hr b ⟨hb.le,le_rfl⟩)).eventually_const_lt hp)] with g hr hp hg ht' hw
  obtain ⟨hk,hu⟩:=forward (h.guide ht) hg.axis h.axis.2.1 hw hx
  obtain ⟨a,ha⟩:=(hg.guide ht').falls hx.1.pos hk hu
  exact ⟨a,x,b,ha,hb,hr,hp⟩

end Chambers.Hinge
