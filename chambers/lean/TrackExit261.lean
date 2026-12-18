import QuietTracks261

/-! An approaching family of networks cannot stop inside an
isolating neighborhood. It exits on the current edge or on one
issuing from its terminal knot. -/
open Filter Set Function
open scoped Topology
noncomputable section
namespace Chambers.Limit
variable {f : Coeff} {p : Space} {z : ℝ → Space}

theorem no_small_connection (C : Local.Coordinates f p) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ g in 𝓝 f, ∀ z, connection g z → ∃ t, r ≤ dist (z t) p := by
  obtain ⟨N,hN,S,hS,h⟩ := C.near
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp hS
  refine ⟨r,hr,?_⟩
  filter_upwards [hN] with g hg z hz
  obtain ⟨M,a,b,hz⟩ := hz
  by_contra! hn
  have hd := strictMono_of_deriv_pos (fun t => h g hg z hz.orbit t (he (hn t)))
  have hc := ends_lt hd (((C.Q_cont g).tendsto a).comp hz.start)
    (((C.Q_cont g).tendsto b).comp hz.stop)
  unfold Local.Coordinates.Q at hc
  rw [(M.isSaddle hz.left).2.1,(M.isSaddle hz.right).2.1] at hc
  exact lt_irrefl _ hc

theorem exits_after {r a v : ℝ} (hz : Trajectory f z) (hv : a ≤ v)
    (ha : dist (z a) p < r) (hu : r ≤ dist (z v) p) :
    ∃ b, a ≤ b ∧ dist (z b) p = r ∧ ∀ t ∈ Icc a b, dist (z t) p ≤ r := by
  have hc : Continuous (fun t => dist (z t) p) := hz.cont.dist continuous_const
  have hk : IsCompact (Icc a v ∩ {t | dist (z t) p = r}) :=
    isCompact_Icc.inter_right (isClosed_eq hc continuous_const)
  obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc hv hc.continuousOn ⟨ha.le,hu⟩
  obtain ⟨b,⟨hb,hbr⟩,hmin⟩ := hk.exists_isLeast ⟨w,hw,hw'⟩
  refine ⟨b,hb.1,hbr,?_⟩
  intro t ht
  by_contra! hh
  obtain ⟨k,hk,hk'⟩ := intermediate_value_Ioo ht.1 hc.continuousOn ⟨ha,hh⟩
  exact (hk.2.trans_le ht.2).not_ge (hmin ⟨⟨hk.1.le,hk.2.le.trans (ht.2.trans hb.2)⟩,hk'⟩)

theorem exits_from {b : Space} {r : ℝ} (hz : connection f z)
    (hlim : Tendsto z atBot (𝓝 b)) (hb : dist b p < r) (hfar : ∃ t, r ≤ dist (z t) p) :
    ∃ x, connection f x ∧ dist (x 0) p = r ∧ ∀ t, t ≤ 0 → dist (x t) p ≤ r := by
  obtain ⟨v,hv⟩ := hfar
  obtain ⟨a,ha⟩ := eventually_atBot.mp
    ((hlim.dist tendsto_const_nhds).eventually (eventually_lt_nhds hb))
  have hav : a ≤ v := le_of_not_gt fun hh => hv.not_gt (ha v hh.le)
  obtain ⟨u,hu,he,hh⟩ := exits_after hz.trajectory hav (ha _ le_rfl) hv
  refine ⟨_,hz.shift u,by simpa using he,fun t ht => ?_⟩
  rcases le_total (t+u) a with h|h
  · exact (ha _ h).le
  exact hh _ ⟨h,by linarith⟩

theorem exits_or_next {a r : ℝ} (hr : 0 < r) (hz : connection f z)
    (ha : dist (z a) p < r) (ho : ∀ z, connection f z → ∃ t, 2*r ≤ dist (z t) p) :
    (∃ b, a ≤ b ∧ dist (z b) p = r ∧ ∀ t ∈ Icc a b, dist (z t) p ≤ r) ∨
    (∃ x, connection f x ∧ dist (x 0) p = 2*r ∧ ∀ t, t ≤ 0 → dist (x t) p ≤ 2*r) := by
  obtain ⟨N,A,B,h⟩ := hz
  rcases lt_or_ge r (dist B p) with he|he
  · obtain ⟨v,hv,hv'⟩ := ((eventually_ge_atTop a).and
      ((h.stop.dist tendsto_const_nhds).eventually (eventually_gt_nhds he))).exists
    exact .inl (exits_after h.orbit hv ha hv'.le)
  obtain ⟨D,w,hw⟩ := N.leaves h.right
  have hw' : connection f w := ⟨N,_,_,hw⟩
  exact .inr (exits_from hw' hw.start (by linarith) (ho _ hw'))

variable {ι : Type*} {l : Ultrafilter ι} {F : ι → Coeff}

theorem successor_connection_local (hfin : (fixed f).Finite) (C : Local.Coordinates f p)
    (hf : Tendsto F l (𝓝 f)) (hx : limiting l F z)
    (hx' : Tendsto z atTop (𝓝 p)) :
    ∃ y, limiting l F y ∧ Trajectory f y ∧ Tendsto y atBot (𝓝 p) := by
  obtain ⟨d,hd,hd'⟩ := no_small_connection C
  obtain ⟨δ,hδ,hδd,hr'⟩ := isolate (p:=p) hfin hd
  let r := δ/2
  have hr := half_pos hδ
  have hrδ : 2*r = δ := by unfold r; ring
  obtain ⟨a,ha⟩ := eventually_atTop.1 (hx'.eventually (Metric.ball_mem_nhds p hr))
  obtain ⟨x,hz,hx⟩ := hx
  have h : ∀ᶠ n in (l:Filter ι),
      (∃ b, a ≤ b ∧ dist (x n b) p = r ∧ ∀ t ∈ Icc a b, dist (x n t) p ≤ r) ∨
      (∃ y, connection (F n) y ∧ dist (y 0) p = δ ∧ ∀ t, t ≤ 0 → dist (y t) p ≤ δ) := by
    filter_upwards [hz,hf.eventually hd',(hx a).eventually
      (Metric.isOpen_ball.mem_nhds (ha a le_rfl))] with n hn hd'' ha'
    rw [← hrδ]
    apply exits_or_next hr hn ha'
    intro z h
    obtain ⟨t,ht⟩ := hd'' z h
    exact ⟨t,hrδ.le.trans (hδd.trans ht)⟩
  have hex : ∃ w : ι → ℝ → Space, (∀ᶠ n in (l:Filter ι), connection (F n) (w n)) ∧
      (∀ᶠ n in (l:Filter ι), r ≤ dist (w n 0) p) ∧
      ∀ t, t ≤ 0 → ∀ᶠ n in (l:Filter ι), dist (w n t) p ≤ δ := by
    rcases Ultrafilter.eventually_or.mp h with h|h
    · obtain ⟨b,hb⟩ := h.choice
      have hb' := late_exit hf (hz.mono fun _ h => h.trajectory.solution) hx ha
        (hb.mono fun _ h => ⟨h.1,h.2.1.ge⟩)
      refine ⟨fun n t => x n (t+b n),hz.mono (fun n h => h.shift (b n)),
        hb.mono (fun _ h => by simpa using h.2.1.ge),?_⟩
      intro t ht
      filter_upwards [hb,hb'.eventually (eventually_ge_atTop (a-t))] with n hn hn'
      exact (hn.2.2 _ ⟨by linarith,by linarith⟩).trans (half_lt_self hδ).le
    · obtain ⟨w,hw⟩ := h.choice
      exact ⟨w,hw.mono (fun _ h => h.1),hw.mono (fun _ h => (half_lt_self hδ).le.trans h.2.1.ge),
        fun t ht => hw.mono (fun _ h => h.2.2 t ht)⟩
  obtain ⟨w,hw,hw₀,hw'⟩ := hex
  obtain ⟨y,hy,hy'⟩ := Solution.extract (hw.mono fun _ h => h.trajectory.solution) hf
  have hy₀ : 0 < dist (y 0) p :=
    hr.trans_le (ge_of_tendsto ((hy' 0).dist tendsto_const_nhds) hw₀)
  have hnear (t) (ht : t ≤ 0) : dist (y t) p ≤ δ :=
    le_of_tendsto ((hy' t).dist tendsto_const_nhds) (hw' t ht)
  have hm : compact f (y 0) ≠ 0 := fun he =>
    (dist_pos.mp hy₀) (hr' _ ⟨hy.mem 0,he⟩ (hnear 0 le_rfl))
  have hy'' : limiting l F y := ⟨w,hw,hy'⟩
  obtain ⟨q,hq,hq'⟩ := (hy''.ends hf hfin).1
  have hqr := le_of_tendsto (hq'.dist tendsto_const_nhds) ((eventually_le_atBot 0).mono hnear)
  exact ⟨y,hy'',hy.trajectory hm,(hr' _ hq hqr) ▸ hq'⟩

theorem successor_connection (h₁ : ¬badFinite f) (h₂ : ¬badInfinity f)
    (hf : Tendsto F l (𝓝 f)) (hx : limiting l F z) (hp : p ∈ fixed f)
    (hx' : Tendsto z atTop (𝓝 p)) :
    ∃ y, limiting l F y ∧ Trajectory f y ∧ Tendsto y atBot (𝓝 p) := by
  obtain ⟨C⟩ := Local.coordinates h₁ h₂ hp
  exact successor_connection_local (finite_fixed h₁ h₂) C hf hx hx'

end Chambers.Limit
