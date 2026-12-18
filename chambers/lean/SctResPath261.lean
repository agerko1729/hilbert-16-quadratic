import SctResBack261
import SctResTurn261
import SctContinuous261

/-! The interval at resonance connects a pair on the
    negative-saddle weak side to the weak attractor section. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Base
open Wheel Chambers.Affine
open Node.Elliptic (Trap)
variable {P : Base} {t : ℝ} {f : Coeff}

theorem trap_forced (h : Trap f) (hr : Rotor f) (hl : LeadingRegular f)
    (hs : Node.Elliptic.Sole f) (ht : 0<tr f 0) : Tests.Forced f 0 :=
  (h.birth hr hl hs.simple hs.2.1).self_of_nhds ⟨hs.1,ht⟩

def moveR (P : Base) (s : ℝ) : RawBase := ((P.a,P.b),(P.e+s,s))
def track (P : Base) (s : ℝ) := (P.moveR s).lift
theorem height_track (P : Base) (s : ℝ) : (P.track s).e=P.e := by
  change P.e+s-s=P.e;ring

namespace Resonant
variable (h : P.Resonant)
include h

theorem self : P.track P.d=P := by
  have he : P.moveR P.d=P.1 := by simp [moveR,e,a,b,d,Base.h]
  rw [track,he,RawBase.lift,h.root.picked];rfl

theorem roots (ht : t∈Icc P.d 0) : (P.track t).Resonant := by
  obtain ⟨x,hx,hn⟩ := ((eventually_mem_nhdsWithin (s:=Ioi P.z)).and h.root.both.2).exists
  have he (y : ℝ) : (P.moveR t).poly y=P.cubic y-(t-P.d)*y^2 := by
    unfold RawBase.poly moveR RawBase.embed cubic e a b d Base.h;ring
  have h₁ : 0<(P.moveR t).poly 0 := by rw [he];simpa [cubic,e] using h.positive
  have h₂ : (P.moveR t).poly x<0 := by
    rw [he];change P.cubic x<0 at hn
    exact (sub_le_self _ (mul_nonneg (sub_nonneg.mpr ht.1) (sq_nonneg _))).trans_lt hn
  obtain ⟨z,hz,hr⟩ := RawBase.descend (h.pos.trans hx) h₁ h₂
  have hg : SecWeak.Gap P.a P.b (P.a*t-P.e) := by
    have hu : P.a*t-P.e≤0 := by linarith only [mul_nonpos_of_nonneg_of_nonpos h.gap.1.le ht.2,h.positive]
    have hv : P.a*P.d-P.e≤P.a*t-P.e := sub_le_sub_right (mul_le_mul_of_nonneg_left ht.1 h.gap.1.le) _
    exact ⟨h.gap.1,lt_of_le_of_lt (by nlinarith only [hu,hv]) h.gap.2⟩
  have he' : (P.track t).z=z := hr.picked
  refine ⟨?_,?_,?_,hz.1.trans_eq he'.symm,ht.2,h.focus.trans_le ht.1⟩
  · rw [height_track];exact hg
  · rw [he'];exact hr.1
  rw [track,RawBase.lift,hr.picked]
  exact sub_neg.mp (((P.moveR t).test _).trans_lt hr.2)

theorem continuity : ContinuousOn (fun t => (P.track t).fromR) (Icc P.d 0) := by
  have hc : Continuous P.moveR := by unfold moveR;fun_prop
  intro u hu
  have ha := h.roots hu
  have ht : ContinuousAt RawBase.lift (P.moveR u) := ha.root.contLift
  have hk : ContinuousAt P.track u := ht.comp hc.continuousAt
  exact (ha.cont.comp hk).continuousWithinAt

theorem support (hb : Trap P.R) : P.fromR.Supported := by
  rcases h.time.eq_or_lt with hz|hd
  · have ht := h.lifted
    rw [h.end_eq hz] at ht ⊢
    apply ht.trapped hz.ge
    rw [show P.W=P.R by simp [W,SecWeak.S,R,hz,e]]
    exact hb
  have hv := (trap_forced hb h.rotor h.lead h.sole (by rw [P.markR.2.1];exact neg_pos.mpr hd)).push h.trans
  rw [act_zero,add_zero] at hv
  have hr := h.shear.eigenvalues 0
  rw [act_zero,add_zero,P.markR.2.1,P.markR.2.2] at hr
  have hs : tr P.V 0^2<4*det P.V 0 := by rw [hr.1,hr.2];nlinarith only [h.focus,hd]
  have hu := h.viewed.live ((neg_pos.mpr hd).trans_eq hr.1.symm) hs
  exact h.lifted.resonance hu hv h.other_eq

theorem reach (hd : P.d<0) (hb : Trap P.R) (hf : P.fromR.Carries f) : Base.access f := by
  let g := fun t => (P.track t).fromR
  have hu : ∀ Q∈g '' Icc P.d 0, Q.Supported := by
    rintro _ ⟨t,ht,rfl⟩
    have hk := h.roots ht
    exact hk.support (h.transfer hk ht.1 rfl rfl (P.height_track _).symm hd hb)
  have hp : P.fromR∈g '' Icc P.d 0 := by
    refine ⟨P.d,left_mem_Icc.mpr hd.le,?_⟩;simp only [g,h.self]
  have he := mem_image_of_mem g (right_mem_Icc.mpr hd.le)
  have hh := hf.transfer (isPreconnected_Icc.image _ h.continuity) hu hp he
  have hz := hu _ he
  have hn := (h.roots (right_mem_Icc.mpr hd.le)).end_eq rfl
  have hzero : (g 0).d=0 := by unfold g;rw [hn];rfl
  exact hz.1.zero_access hzero hz hh

end Resonant

theorem Valid.coverage (v : P.Valid) (ht : t∈Ioo 0 (P.stop 0)) (hu : P.F 0 t∈U)
    (hc : (sizes (P.F 0 t) 0).2=2) : Base.access (P.F 0 t) := by
  rcases le_or_gt 0 P.d with hd|hd
  · exact v.nonnegative ht hd hu hc
  have hh := v.high_trace ht hu hc
  let T := fun u => tr (P.F 0 u) (peg 1)
  have hw : T 0<0 := by simpa [T,P.flow] using hd
  have hC : Continuous T := by unfold T;simp only [P.flow];fun_prop
  obtain ⟨s,hs,hz⟩ := intermediate_value_Icc ht.1.le hC.continuousOn ⟨hw.le,hh.le⟩
  have hl : 0<s := hs.1.lt_of_ne (by rintro rfl;exact hw.ne hz)
  have w : Crossed P s := ⟨v,⟨hl,hs.2.trans_lt ht.2⟩,hz⟩
  have hb := v.back ht (regular_forced hu (P.origin ..) (by rw [hc];norm_num)) hs.1 hs.2
  have hv := (trap_forced hb (v.rotor ⟨hs.1,w.active.2⟩) (leading_of_good_infinity (v.sector hs.1).infty.1)
    (v.sole le_rfl _) (by rw [mark];positivity)).push w.push.inverse
  rw [act_zero,neg_zero,add_zero] at hv
  apply w.aligned.reach w.time (Sct.trapped hv w.aligned.rotor w.aligned.sole.2.1)
  rw [w.invert];exact (v.strong ht hu hc).2

end Chambers.Sct.Base
