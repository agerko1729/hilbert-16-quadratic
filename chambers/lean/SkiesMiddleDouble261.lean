import SkiesMiddleCarryWell261

/-! The lower part of the finite double-nest base reaches
the zero-saddle-trace platform. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Wheel Trine
variable {w z : Data} {s t : ℝ}
def neutralRate (w : Data) := w.k*b w*(lip w-a w)
def tracePoint (w : Data) := atRate w (neutralRate w)

theorem saddle_zero (h : w.Roots) : tr (tracePoint w).f (tracePoint w).s=0 := by
  have hh := rate_saddle h (neutralRate w)
  have he : w.B*tr (atRate w (neutralRate w)).f w.s=0 := by
    rw [hh];unfold neutralRate
    linear_combination b w * lip_id h
  exact (mul_eq_zero.mp he).resolve_left h.posB.ne'
theorem neutral_up (h : w.Roots) (ha : a w<lip w) : 0<neutralRate w :=
  mul_pos (mul_pos h.posK (posB h)) (sub_pos.mpr ha)
theorem Works.traceWake (hw : Works w) (h : w.Roots) (ha : a w<lip w) : Wake (tracePoint w) := by
  obtain ⟨t,hh⟩ := hw
  have hu : neutralRate w<t := by
    have hd := mul_pos h.posB hh.positive
    have hp := saddle_zero h
    change 0<w.B*tr (atRate w t).f w.s at hd
    change tr (atRate w (neutralRate w)).f w.s=0 at hp
    have hv := rate_saddle h (neutralRate w)
    rw [hp,mul_zero] at hv
    rw [rate_saddle h] at hd
    linarith only [hd,hv]
  have he := hh.wake (t:=neutralRate w) ⟨neutral_up h ha,by rw [rt];exact hu.le⟩
  rwa [reset] at he

theorem Common.upRate (hc : Common z w) (h : w.Roots) (ha : a w≤a z) : neutralRate z≤neutralRate w := by
  unfold neutralRate;rw [hc.k,hc.uniform.1,hc.uniform.2.2.2.2.1]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left ha _) (mul_pos h.posK (posB h)).le
theorem Common.det_grows (hc : Common z w) (h : w.Roots) (g : z.Roots) (ha : a w≤a z) :
    det w.f w.q≤det z.f z.q := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos h.hC)
  rw [h.dq,←hc.C,g.dq]
  change w.k*w.C*a w*b w*u w≤z.k*z.C*a z*b z*u z
  rw [hc.k,hc.C,hc.uniform.1,hc.uniform.2.1]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ha (mul_pos h.posK h.hC).le) (posB h).le) (posU h).le

theorem Works.grows (hw : Works w) (h : Sheet w) (g : Sheet z) (hc : Common z w)
    (ha : a w≤a z) (hl : a z<lip z) : Works z := by
  have hv := hw.traceWake h.h (ha.trans_lt (hl.trans_eq hc.uniform.2.2.2.2.1))
  have h₁ : (tracePoint w).Roots := at_roots h.h _
  have h₂ : (tracePoint z).Roots := at_roots g.h _
  have hs : Stretch.Wide (tracePoint w) (tracePoint z) :=
    ⟨⟨hc.k,hc.C,hc.B,hc.v⟩,h₁,h₂,saddle_zero h.h,saddle_zero g.h,by
      change w.A≤z.A
      unfold a at ha;rw [hc.C] at ha;exact (sub_le_sub_iff_right _).mp ha⟩
  have hp := neutral_up g.h hl
  have ht : 0<tr (tracePoint z).f (tracePoint z).q := at_pos g.h hp
  have hh : tr (tracePoint z).f (tracePoint z).q≤tr (tracePoint w).f (tracePoint w).q := by
    apply le_of_mul_le_mul_left _ g.h.hC
    change z.C*tr (atRate z _).f z.q≤z.C*tr (atRate w _).f w.q
    rw [at_rate g.h,hc.C,at_rate h.h]
    exact hc.upRate h.h ha
  have hf : Turns (tracePoint w) := by
    obtain ⟨G,hG⟩ := hv
    simpa only [Turns,Node.Focus,trace_jac,determinant_jac] using hG.focus
  have hg : Turns (tracePoint z) := ((pow_le_pow_left₀ ht.le hh 2).trans_lt hf).trans_le
    (mul_le_mul_of_nonneg_left (hs.toCommon.det_grows h₁ h₂ ha) (by norm_num))
  exact crossing g.h g.hs ⟨hp,hs.carries hv hg ht g.hs⟩ (saddle_zero g.h).ge

namespace Deck
variable {f : Coeff}
theorem toward (h : Sheet w) (hw : Works w) : Carries w f↔Carries (platform (encode false w)) f := by
  rcases le_total (lip w) (a w) with hl|hl
  · exact down h hw hl
  let x := encode false w
  have hd := bare h
  have he : atRoot false x (a w)=w := encoded false h
  have hu : a w≤ridge x := hl.trans_eq (ridge_of h).symm
  have hv (s : ℝ) (hs : s∈Icc (a w) (ridge x)) : Works (atRoot false x s) := by
    rcases hs.2.eq_or_lt with rfl|hr
    · exact hd.cap
    have hh : left false x<s := by rw [left_id];exact (b_lt h.h).trans_le hs.1
    have hc := common false x s (a w)
    rw [he] at hc
    exact hw.grows h (hd.sheet hh) hc (by rw [a_val];exact hs.1) (by rwa [a_val,ridge_val])
  have hh := carry_arc (f:=f) (F:=atRoot false x) hu
    (fun _ _=>cRoot (X:=fun _=>x) hd (fun _=>continuousAt_const) continuousAt_id) hv
  rw [he] at hh
  exact hh
end Deck

theorem Double.linked (h : Double w) (g : Double z) : JoinedIn U w.f z.f := by
  have ha := at_sheet h.h h.hu
  have hb := at_sheet g.h g.hu
  have he := Deck.toward (f:=w.f) ha ((reuse _ _).mpr h.works)
  have hg := Deck.toward (f:=w.f) hb ((reuse _ _).mpr g.works)
  have hh := (Deck.bare ha).slide (f:=w.f) (Deck.bare hb)
  have ht := (he.trans (hh.trans hg.symm)).mp ((Carries.rate_iff _ _).mpr (double_hold h))
  exact ((Carries.rate_iff _ _).mp ht).join (double_hold g)
end Chambers.Skies.Median