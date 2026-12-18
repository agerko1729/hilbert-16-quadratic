import SpokeAhead261

/-! A periodic orbit on the marked side, together with
    a rising saddle, detects a two-cycle interval. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine Wheel
variable {a : Pair} {s t y : ℝ}
private theorem h₀ : (1:ℝ)^2=1 := by norm_num
variable (h : a.RailData) (ha : angularTag (a.form 0)=1)
include h ha

theorem RailData.mark_seen (ht : 0<t) (ho : Tests.At (a.form (t-a.β)) (1,0)) :
    t∈(h.route ha).seen := by
  have hs := (Duplex.good ho).2
  rw [field_trace,field_det,a.axis_trace,a.axis_index,←h.squared] at hs
  have he : 0≤a.cap := Real.sqrt_nonneg _
  have hv : t<a.cap := by nlinarith only [he,ht,hs]
  have hm := ho.push (a.frame h₀ _)
  rw [base h₀] at hm
  have hn : (field (a.turn t)).trace 0 ≠ 0 := by rw [field_trace,a.turn_trace];exact ht.ne'
  obtain ⟨K,hK,hS⟩ := hm.showUp.resolve_left hn
  obtain ⟨x,hx⟩ := (h.route ha).crossing ⟨ht,hv⟩ hK hS
  exact ⟨x,K,hx⟩

theorem RailData.sufficient (hg : a.Favourable) (hs : 0≤s)
    (hu : a.Hub s y) (hd : 0≤a.traceR s y) (ht : s≤t) (hpos : 0<a.traceR s y ∨ s<t)
    (hsee : t∈(h.route ha).seen) : (h.route ha).Works := by
  let L := h.route ha
  have hsub : L.seen⊆Icc 0 L.top := by
    rintro _ ⟨x,K,k⟩;exact ⟨k.ht.1.le,k.ht.2.le⟩
  have hc := isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hsub isClosed_Icc)
  obtain ⟨E,hE,he⟩ := hc.exists_isGreatest ⟨t,subset_closure hsee⟩
  have hte := he (subset_closure hsee)
  obtain ⟨x,K,k⟩ := hsee
  have hp := k.ht.1.trans_le hte
  apply h.projection ha hp _ hE (fun _ h => he (subset_closure h))
  rcases (ht.trans hte).eq_or_lt with he|he
  · subst E
    exact hu.rises h (hpos.resolve_right hte.not_gt)
  exact (h.hub E).rises h (hu.ahead (h.hub E) h hg hs he hd)

end Chambers.Twin.Pair