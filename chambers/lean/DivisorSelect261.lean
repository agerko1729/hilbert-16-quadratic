import DivisorAdjust261

/-! A common regularization parameter exists on a finite set
of compactified connecting arcs. Only the mean divergence
along each meridian needs to stay positive. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Divisor.Gauge
open Chambers.Divisor.Chart
variable {f : Coeff} (C : Gauge f) {q : Space} {δ b : ℝ} {N : Network f}

theorem average_pos (he : 0 < C.exponent) (hb : 0 < b) (hq : q ∈ disk) (hn : q.1 ≠ 0)
    (h : ∀ s ∈ Icc (0:ℝ) 1, b ≤ C.U (m (s • pt q))) : 0 < C.average b (0,pt q) := by
  have hi : pt q ≠ 0 := smul_ne_zero (inv_ne_zero (by linarith [hq.2])) hn
  have h₁ (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) :
      0 ≤ s*C.adjusted b (0,s • pt q) ∧ (s < 1 → 0 < s*C.adjusted b (0,s • pt q)) := by
    have hlow := h s ⟨hs.1.le,hs.2⟩
    have ht := hb.trans_le hlow
    have hu := hw hq ⟨hs.1.le,hs.2⟩
    have he : 0 ≤ W (s • pt q) := (sub_nonneg.mpr hs.2).trans hu
    have hv := C.pos (m (s • pt q)) (smul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (smul_ne_zero hs.1.ne' hi))
    have hr := rpos (s • pt q)
    have hp := hs.1
    rw [C.adjusted_base he hlow,density]
    constructor
    · have hh := Real.rpow_nonneg he C.exponent
      positivity
    intro hh
    have hk := Real.rpow_pos_of_pos (lt_of_lt_of_le (sub_pos.mpr hh) hu) C.exponent
    positivity
  have hh : Continuous (fun s : ℝ => s*C.adjusted b (0,s • pt q)) :=
    continuous_id.mul ((C.cadjusted he hb).comp (continuous_const.prodMk (continuous_id.smul continuous_const)))
  exact intervalIntegral.integral_pos zero_lt_one hh.continuousOn (fun s hs => (h₁ s hs).1)
    ⟨1/2,by norm_num,(h₁ (1/2) (by norm_num)).2 (by norm_num)⟩

theorem average_eq (hd : 0 < δ) (hb : 0 < b) (hq : q ∈ disk)
    (h : ∀ s ∈ Icc (0:ℝ) 1, b ≤ C.U (m (s • pt q))) :
    Flux.smooth (C.V δ) 0 (pt q-0) ∧ C.average b (δ,pt q) = Flux.mean (C.V δ) 0 (pt q-0) := by
  have h₀ (s) (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ W (s • pt q) := (sub_nonneg.mpr hs.2).trans (hw hq hs)
  constructor
  · intro s hs
    rw [Flux.ray,sub_zero,zero_add]
    exact C.smoothV hd (h₀ _ hs) (hb.trans_le (h _ hs)).ne'
  unfold average Flux.mean
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  simp only [Flux.ray,sub_zero,zero_add,C.adjusted_eq (h₀ _ hs) hb (h _ hs) hd]

theorem selectV {S : Set Space} (hS : IsCompact S) (hne : S.Nonempty)
    (he : 0 < C.exponent) (hsub : S ⊆ disk) (hz : ∀ q ∈ S, q.1 ≠ 0)
    (hseg : ∀ q ∈ S, ∀ t ∈ Icc (0:ℝ) 1, 0 < C.U (m (t • pt q))) :
    ∃ δ > (0:ℝ), ∀ q ∈ S, Flux.smooth (C.V δ) 0 (pt q-0) ∧ 0 < Flux.mean (C.V δ) 0 (pt q-0) := by
  let g := fun z : Space × ℝ => C.U (m (z.2 • pt z.1))
  have hg : ContinuousOn g (S ×ˢ Icc 0 1) := by
    intro q hq
    have hc := (cont (hsub hq.1).2).comp (f:=Prod.fst) continuousAt_fst
    exact ((C.smooth.continuous.comp smoothm.continuous).continuousAt.comp
      (continuousAt_snd.smul hc)).continuousWithinAt
  obtain ⟨r,hr,hm⟩ := (hS.prod isCompact_Icc).exists_isMinOn (hne.prod (nonempty_Icc.mpr zero_le_one)) hg
  let b := g r
  have hb : 0 < b := hseg _ hr.1 _ hr.2
  have hl (q) (hq : q ∈ S) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : b ≤ C.U (m (t • pt q)) :=
    hm (show (q,t) ∈ S ×ˢ Icc 0 1 from ⟨hq,ht⟩)
  have ht : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ q ∈ S, 0 < C.average b (δ,pt q) := by
    apply hS.eventually_forall_of_forall_eventually
    intro q hq
    have hc : ContinuousAt (fun z : ℝ × Space => C.average b (z.1,pt z.2)) (0,q) :=
      (C.caverage he hb).continuousAt.comp (continuousAt_fst.prodMk
        ((cont (hsub hq).2).comp (f:=Prod.snd) (x:=((0:ℝ),q)) continuousAt_snd))
    exact hc.eventually_const_lt (C.average_pos he hb (hsub hq) (hz _ hq) (hl _ hq))
  have hd : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u := self_mem_nhdsWithin
  obtain ⟨δ,hδ,ht⟩ := (hd.and (ht.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨δ,hδ,?_⟩
  intro q hq
  obtain ⟨hs,hv⟩ := C.average_eq hδ hb (hsub hq) (hl _ hq)
  exact ⟨hs,hv ▸ ht _ hq⟩

theorem no_pivot' (h : N.Pivot 0) (hs : Network.sense f 0 < 0)
    (hh : C.Scale) (ho : 0 < C.U (0,1)) (hb : C.b < 0) (hd : 0 ≤ C.exponent)
    {v : Plane} (hv : v ≠ 0) (hr : ∀ w ≥ (0:ℝ), 0 < C.U (v,w)) : False := by
  rcases eq_or_lt_of_le hd with h₀ | hpos
  · exact C.no_pivot h hs hh ho hb (.inl h₀.symm) hv hr
  obtain ⟨a,ha⟩ := N.inhabit
  obtain ⟨S,hS⟩ := Wheel.spherical_tracks (N.go a ha a ha)
  obtain ⟨q,hq,_⟩ := hS.ray h hv
  have h₁ (q : Space) (hq : q ∈ S) (s) (ht : s ∈ Icc (0:ℝ) 1) :
      0 < C.U (m (s • pt q)) :=
    C.chart_segment hh ho (N.disk_mem (hS.sub hq)) (C.meridian h hs hh ho hb hv hr _ (hS.sub hq)) ht
  have hne (q : Space) (hq : q ∈ S) : q.1 ≠ 0 := by simpa [Sense.vector] using h.vector_ne (hS.sub hq)
  obtain ⟨δ,_,hδ⟩ := C.selectV hS.size ⟨q,hq⟩ hpos (fun _ hq => N.disk_mem (hS.sub hq)) hne h₁
  let F := fun q => -Flux.flux (C.V δ) 0 (pt q-0)
  apply lt_irrefl (F a)
  apply hS.climb F
  · intro q hq
    exact ((hδ _ hq).1.cont.comp (f:=fun q => pt q-0)
      ((cont (N.disk_mem (hS.sub hq)).2).sub continuousAt_const)).neg
  intro i j z e hsub
  apply strictMono_of_deriv_pos
  intro t
  obtain ⟨ht,hu⟩ := hδ _ (hsub (mem_range_self t))
  have he := chart_turn (e.orbit.mem t) (spin h hs e t)
  have hv' : FourCycles.wedge ((2*R (pt (z t))^2)⁻¹ • K f (pt (z t))) (C.V δ (pt (z t))) = 0 := by
    simp [V,FourCycles.wedge]; ring
  have ha := (Flux.rate (ode e.orbit t) ht hv').neg
  change 0 < deriv (-fun t => Flux.flux (C.V δ) 0 ((pt ∘ z) t-0)) t
  rw [ha.deriv]
  exact neg_pos.mpr (mul_neg_of_neg_of_pos he hu)

end Chambers.Divisor.Gauge
