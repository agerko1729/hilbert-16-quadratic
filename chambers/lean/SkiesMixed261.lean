import SkiesShear261

/-! A mixed circuit around the lone equilibrium excludes every
periodic image enclosing it. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Trine.Data.Roots
open Chambers.Affine Wheel Skies Chart
variable {w : Data} (h : w.Roots) {S : Set Space} {K : Set Plane} {N : Network w.f}
include h

theorem solitary (H : Framed (translated (-w.f) w.r) K (extFrame Id2 (-w.r) '' S))
    (hy : ∀ q∈S, q.1.2<0) :
    ∀ p ∈ closure (Wheel.inner K), vel (translated (-w.f) w.r) p=0 → p=0 := by
  have ha : 0 < -w.r.2 := by rw [w.mark]; exact neg_pos.mpr (div_neg_of_neg_of_pos (by norm_num) h.v)
  obtain ⟨hb,_⟩ := H.line (a:=0) (b:= -1) ha (by
    rintro _ ⟨x,hx,rfl⟩
    simp [ext_apply,act_id]
    linarith only [hy _ hx])
  intro p hp hz
  rw [shift_vel,Node.neg_vel,neg_eq_zero] at hz
  have hp' : p∈K ∪ Wheel.inner K := (H.toSweep.closure_cases hp).elim Or.inr (fun hi => .inl hi.1)
  have hx := hb p hp'
  have he := h.alone hz (show (p+w.r).2≤0 by simp only [Prod.snd_add]; linarith only [hx])
  exact add_right_cancel (he.trans (zero_add _).symm)

theorem no_mixed (hN : N.Pivot w.r) (hm : Tests.Present (field w.f) w.r) : False := by
  let g := translated (-w.f) w.r
  have he : w.rush 0=g := by simp [rush,w.skew_zero,g]
  have hS : Ribbon w.f w.r N.support := .inr ⟨_,hN,rfl⟩
  have ht : tr g 0 < 0 := by
    rw [show tr g 0=tr (-w.f) w.r from shift_tr _ _,Node.neg_tr]
    exact neg_neg_of_pos (pos_of_mul_pos_right (h.tv.symm ▸ h.low hS) h.v.le)
  have hd : 0<det g 0 := by rw [show det g 0=det (-w.f) w.r from shift_det _ _,Node.neg_det];exact hN.pos
  have hr : 0 < Network.sense (-w.f) w.r := by
    rw [sense_neg,h.sense,w.mark]
    exact neg_pos.mpr (div_neg_of_neg_of_pos (by norm_num) h.v)
  obtain ⟨K,H⟩ := network_frame (reversed_pivot hN) hr
  have hy (q : Space) (hq : q∈(Skies.reversed N).support) : q.1.2<0 :=
    h.rot₂ hS ((reversed_support N).subset hq)
  have hx := push (-w.f) w.r
  have hshow := present_push hx (present_rev hm)
  simp only [act_id,add_neg_cancel] at hshow
  obtain ⟨G,hG,hc⟩ := hshow.resolve_left (show (field g).trace 0≠0 by rw [field_trace];exact ht.ne)
  have hsig := h.signed_rush 0
  rw [he] at hsig
  have he' := hsig.member ((field_eval _ _).trans H.base) hG hc
  have hg := enclosed H (fun _ hi => h.equatorial hN hi) hd hG hc
  have hlim : Tendsto w.rush (𝓝[>] (0:ℝ)) (𝓝 g) := he ▸ (h.cRush.tendsto 0).mono_left nhdsWithin_le_nhds
  apply mixed_obstruction H.toSweep
    (leading_of_good_infinity (mt hx.inverse.infinity (Node.neg_infinity h.chart.infty.1)))
    (simple_push hx (simple_rev h.regular_roots)) (h.solitary H hy) ht hd he' hg
    (Q:=w.rush) hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hf := h.rush_fixed t
  obtain ⟨hu,hv⟩ := h.rush_inward ht H hy
  exact ⟨hu,hv,hf.subset,unique_of_signed (hf.subset H.base) (h.signed_rush t)⟩

end Chambers.Trine.Data.Roots
