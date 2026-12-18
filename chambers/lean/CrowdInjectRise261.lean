import CrowdInjectSlide261
/-! A positive expanding saddle and a marked orbit after
an upward crossing force a terminal two-orbit interval. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open SecPair.Base
variable {P : SecPair.Base} {t c : ℝ}

theorem Lobe.late (w : Lobe P) (hd : P.d≤0) (ht : t∈w.path.seen)
    (hp : 0<tr (P.F t) (Wheel.peg 1)) : Ready P := by
  let L:=w.path
  have hsub : L.seen⊆Icc 0 L.top := by rintro _ ⟨x,K,h⟩;exact ⟨h.ht.1.le,h.ht.2.le⟩
  have hc := isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hsub isClosed_Icc)
  obtain ⟨E,hE,he⟩ := hc.exists_isGreatest ⟨t,subset_closure ht⟩
  have hu := he (subset_closure ht)
  have hb : 0<t := by obtain ⟨x,K,b⟩:=ht;exact b.ht.1
  refine ⟨w,CrowdPair.Route.projection ⟨hb.trans_le hu,w.bounded hE⟩ ?_ hE (fun _ h => he (subset_closure h))⟩
  change 0<tr (P.F E) (Wheel.peg 1)
  rw [P.flow] at hp ⊢
  have hv : 0<P.a-P.u+P.x/2*P.d-P.d := by
    apply pos_of_mul_pos_right _ hb.le
    linarith only [hd,hp]
  linarith only [hp,mul_nonneg (sub_nonneg.mpr hu) hv.le]

namespace Inject
def trip (P : SecPair.Base) (c t : ℝ) := next (slide P t) (c-t)
def low (P : SecPair.Base) (c : ℝ) := P.d+(1+2*P.u-P.a)*c
def high (P : SecPair.Base) (c : ℝ) := P.d+(1+P.u)*c
def turn (P : SecPair.Base) (c : ℝ) := -low P c/(P.a-P.u)

theorem gauge (w : Lobe P) (hc : 0<c) :
    cost P c 0*tr ((next P c).F (rate P c 0)) (Wheel.peg 1)=high P c := by
  have he := ((transfer w hc).eigenvalues (Wheel.peg 1)).1
  rw [add_zero,show Affine.act (lift P c) (Wheel.peg 1)=Wheel.peg 1 by simp [lift,Affine.act,Wheel.peg],
    smul_tr,(traces ..).2.2] at he
  exact he
theorem trip_begin (P : SecPair.Base) (c : ℝ) : trip P c 0=next P c := by simp [trip,slide,make_self]
theorem trip_d (P : SecPair.Base) (c t : ℝ) :
    (trip P c t).d=(low P c+(P.a-P.u)*t)/scale (slide P t) (c-t) := by
  rw [trip,dval,slide_d,slide_a,slide_u];unfold low;ring
theorem trip_high (P : SecPair.Base) (c t : ℝ) : high (slide P t) (c-t)=high P c := by
  unfold high;rw [slide_d,slide_u];ring

structure Rise (P : SecPair.Base) (c : ℝ) : Prop extends Lobe P where
  time : 0<c
  bound : (1+P.u)*c<2
  slant : 0<P.r
  seat : 0<land P c
  bottom : low P c<0
  top : 0<high P c
  present : Marked (boost P c)

theorem launch (w : Lobe P) (hc : 0<c) (hb : (lifted w c).path.Ok (rate P c 0))
    (hd : (next P c).d<0) : Rise P c := by
  have ht := small w hc hb.valid
  obtain ⟨hr,hl⟩ := right w hc hb
  have hn : low P c<0 := by
    rw [dval,div_lt_iff₀ (scale_pos w c),zero_mul] at hd
    exact hd
  have hp : 0<high P c := by rw [←gauge w hc];exact mul_pos (gain_cost w hc) hb.positive
  obtain ⟨G,_,hG,hM,_⟩ := hb.double.pair
  obtain ⟨x,hx⟩ := (lifted w c).path.crossing hb.valid hG hM
  exact ⟨w,hc,ht,hr,hl,hn,hp,(kept w hc ht).mpr ⟨x,G,hx⟩⟩

namespace Rise
variable (h : Rise P c)
include h
theorem gain : 0<P.a-P.u := by
  apply pos_of_mul_pos_left _ h.time.le
  have he:=h.bottom
  have hp:=h.top
  unfold low high at *
  linarith only [he,hp]
theorem ending : turn P c∈Ioo 0 c := by
  refine ⟨div_pos (neg_pos.mpr h.bottom) h.gain,(div_lt_iff₀ h.gain).mpr ?_⟩
  have he:=h.top
  unfold low high at *
  linarith only [he]
theorem goal : low P c+(P.a-P.u)*turn P c=0 := by
  rw [turn,mul_div_cancel₀ _ h.gain.ne',add_neg_cancel]
theorem early (ht : t∈Icc 0 (turn P c)) : low P c+(P.a-P.u)*t≤0 := by
  linarith only [mul_le_mul_of_nonneg_left ht.2 h.gain.le,h.goal]
theorem frame (ht : t∈Icc 0 (turn P c)) : Lobe (slide P t) := by
  refine ⟨?_,by rw [slide_a];exact h.peg,by rw [slide_a,slide_u];exact h.radial⟩
  rw [slide_u]
  have hp : 0<1+2*P.u-P.a := by linarith only [h.radial,h.toLobe.up]
  have he:=h.early ht
  unfold low d at he
  have hn : (slide P t).x<0 := by
    rw [slide_x]
    linarith only [he,h.slant,mul_pos hp (sub_pos.mpr (ht.2.trans_lt h.ending.2))]
  have hv : P.x≤(slide P t).x := by
    rw [slide_x]
    exact le_add_of_nonneg_right (mul_nonneg (add_pos one_pos h.toLobe.up).le ht.1)
  nlinarith only [hn,hv,h.definite]
theorem works (ht : t∈Icc 0 (turn P c)) : Ready (trip P c t) := by
  have b:=h.frame ht
  have hh : t∈Ico 0 c := ⟨ht.1,ht.2.trans_lt h.ending.2⟩
  have hs := sub_pos.mpr hh.2
  have hc : (1+(slide P t).u)*(c-t)<2 := by
    rw [slide_u]
    linarith only [h.bound,mul_nonneg (add_pos one_pos h.toLobe.up).le ht.1]
  have hn : (trip P c t).d≤0 := by
    rw [trip_d]
    exact div_nonpos_of_nonpos_of_nonneg (h.early ht) (scale_pos b _).le
  have he:=moved h.toLobe h.time h.bound h.slant h.seat h.present hh b
  have hp := h.top
  rw [←trip_high P c t,←gauge b hs] at hp
  exact (lifted b (c-t)).late hn ((kept b hs hc).mp he) (pos_of_mul_pos_right hp (gain_cost b hs).le)
end Rise
end Inject
end Chambers.Fence.Crowd
