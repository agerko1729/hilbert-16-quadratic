import DivisorGauge261

/-! Forward angular propagation of a closed predicate along a directed
saddle network, including its stationary vertices. -/
open Filter Set Function
open scoped Topology
noncomputable section
namespace Chambers.Divisor
open Chambers.Affine Sense
variable {f : Coeff} {N : Network f} {i j q : Space} {z : ℝ → Space}

theorem rises {u : ℝ → ℝ} {k t : ℝ} (hd : HasDerivAt u k t) (hk : 0 < k) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), u t < u (t+s) := by
  filter_upwards [hd.tendsto_slope_zero_right.eventually (eventually_gt_nhds hk),
    self_mem_nhdsWithin] with s hs hpos
  exact sub_pos.mp (pos_of_mul_pos_right hs (inv_pos.mpr hpos).le)

theorem spin (h : N.Pivot 0) (hs : Network.sense f 0 < 0) (e : N.Track i j z) (t : ℝ) :
    wedge (z t).1 (compact f (z t)).1 < 0 := by
  have ha := neg_of_mul_pos_right (h.turning e t) hs.le
  rw [←wedge_speed h.zero] at ha
  simp only [vector,smul_zero,sub_zero] at ha
  convert ha using 1
  simp [wedge,compact]; ring

theorem starts (h : N.Pivot 0) (hs : Network.sense f 0 < 0) (e : N.Track i j z) :
    ∀ᶠ t in atBot, wedge i.1 (z t).1 < 0 := by
  have hn : i.1 ≠ 0 := by simpa [vector] using h.vector_ne (N.knot_mem e.left)
  let A := fun u : Space => wedge i.1 u.1
  let B := fun u : Space => Collar.dot i.1 u.1
  let Φ := fun u => A u/B u
  have ha : Continuous A := by unfold A wedge; fun_prop
  have hb : Continuous B := by unfold B Collar.dot; fun_prop
  have hf : 0 < B i := by simpa [B,Collar.dot,Affine.sq,pow_two] using sq_pos hn
  obtain ⟨r,hr⟩ := eventually_atBot.1 (e.start.eventually (hb.continuousAt.eventually_const_lt hf))
  have hd (t : ℝ) (ht : t ≤ r) :
      HasDerivAt (Φ ∘ z) (Affine.sq i.1*wedge (z t).1 (compact f (z t)).1/B (z t)^2) t := by
    have hx := Lyap.Xrate (e.orbit.ode t)
    have hy := Lyap.Yrate (e.orbit.ode t)
    have hw := (hy.const_mul i.1.1).fun_sub (hx.const_mul i.1.2)
    have hv := (hx.const_mul i.1.1).fun_add (hy.const_mul i.1.2)
    refine (hw.div hv (hr t ht).ne').congr_deriv ?_
    dsimp [B,Collar.dot,Affine.sq,wedge]
    ring
  have hh : StrictAntiOn (Φ ∘ z) (Iic r) := by
    apply strictAntiOn_of_deriv_neg (convex_Iic r) (fun t ht => (hd _ ht).continuousAt.continuousWithinAt)
    intro t ht
    have ht' := interior_subset ht
    rw [(hd _ ht').deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos hn) (spin h hs e _))
      (sq_pos_of_pos (hr _ ht'))
  have ht : Tendsto (Φ ∘ z) atBot (𝓝 (Φ i)) :=
    (ha.continuousAt.div hb.continuousAt hf.ne').tendsto.comp e.start
  have he : Φ i=0 := by simp [Φ,A,wedge,mul_comm]
  filter_upwards [eventually_le_atBot r] with t htr
  have hu : t-1 < t := by linarith
  have hl : Φ (z (t-1)) ≤ Φ i := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_lt_atBot (t-1)] with s hs'
    exact (hh (hs'.trans_le (hu.le.trans htr)).le (hu.le.trans htr) hs').le
  rw [he] at hl
  have hm : A (z t)/B (z t) < 0 := lt_of_lt_of_le (hh (hu.le.trans htr) htr hu) hl
  simpa only [zero_mul] using (div_lt_iff₀ (hr _ htr)).1 hm

theorem clockwise (h : N.Pivot 0) (hs : Network.sense f 0 < 0) (e : N.Track i j z) (t : ℝ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), wedge (z t).1 (z (t+s)).1 < 0 := by
  have hx := Lyap.Xrate (e.orbit.ode t)
  have hy := Lyap.Yrate (e.orbit.ode t)
  have hd := ((hy.const_mul (z t).1.1).fun_sub (hx.const_mul (z t).1.2)).neg
  filter_upwards [rises hd (neg_pos.mpr (spin h hs e t))] with s hs'
  change -wedge (z t).1 (z t).1 < -wedge (z t).1 (z (t+s)).1 at hs'
  simpa [wedge,mul_comm] using neg_lt_neg_iff.mp hs'

theorem spread (h : N.Pivot 0) (hs : Network.sense f 0 < 0) {S : Set Space} (hc : IsClosed S)
    (step : ∀ q ∈ N.support, q ∈ S → ∀ᶠ r in 𝓝 q, wedge q.1 r.1 < 0 → r ∈ S)
    (hq : q ∈ N.support) (ha : q ∈ S) : N.support ⊆ S := by
  have move {i j z} (e : N.Track i j z) {a b : ℝ} (he : z a ∈ S) (hab : a ≤ b) : z b ∈ S := by
    obtain ⟨t,⟨ht,h₀⟩,hm⟩ := (isCompact_Icc.inter_right (hc.preimage e.orbit.cont)).exists_isMaxOn
      ⟨a,left_mem_Icc.mpr hab,he⟩ continuous_id.continuousOn
    rcases eq_or_lt_of_le ht.2 with rfl|hlt
    · exact h₀
    have he' : Tendsto (fun s => z (t+s)) (𝓝[>] (0:ℝ)) (𝓝 (z t)) := by
      simpa [Function.comp_def] using ((e.orbit.cont.comp (continuous_const.add continuous_id)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    have hn := he'.eventually (step _ (N.track_mem e t) h₀)
    have hpos : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s ∧ s < b-t := Eventually.and self_mem_nhdsWithin
      ((eventually_lt_nhds (sub_pos.mpr hlt)).filter_mono nhdsWithin_le_nhds)
    obtain ⟨s,hs',h₁,h₂,h₃⟩ := (hn.and ((clockwise h hs e t).and hpos)).exists
    have hl : t+s ≤ t := hm ⟨⟨by linarith [ht.1],by linarith⟩,hs' h₁⟩
    linarith
  have arrive {i j z} (e : N.Track i j z) {a : ℝ} (he : z a ∈ S) : j ∈ S :=
    hc.mem_of_tendsto e.stop ((eventually_ge_atTop a).mono fun _ ht => move e he ht)
  have leave {i j z} (e : N.Track i j z) (he : i ∈ S) (t : ℝ) : z t ∈ S := by
    obtain ⟨a,h₁,h₂,h₃⟩ := ((e.start.eventually (step _ (N.knot_mem e.left) he)).and
      ((starts h hs e).and (eventually_le_atBot t))).exists
    exact move e (h₁ h₂) h₃
  have hm : ∃ i ∈ N.knots, i ∈ S := by
    rcases hq with hi|⟨_,_,_,e,t,rfl⟩
    · exact ⟨_,hi,ha⟩
    exact ⟨_,e.right,arrive e ha⟩
  obtain ⟨i,hi,he⟩ := hm
  have hall (j) (hj : j ∈ N.knots) : j ∈ S :=
    N.propagate (fun _ _ _ e hu => arrive e (leave e hu 0)) hi he hj
  rintro x (hx|⟨_,_,_,e,t,rfl⟩)
  · exact hall x hx
  exact leave e (hall _ e.left) t

end Chambers.Divisor
