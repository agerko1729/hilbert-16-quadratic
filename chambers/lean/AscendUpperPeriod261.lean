import AscendUpperNet261

/-! Uniform period bounds for compactified orbits that remain
in a prescribed closed region without a saddle network. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Limit
variable {ι : Type*} {l : Ultrafilter ι} {f : Coeff} {F : ι → Coeff} {T : ι → ℝ}
  {x : ℝ → Space} {p : Space} {S : Set Space}

def limitWithin (l : Ultrafilter ι) (F : ι → Coeff) (T : ι → ℝ) (S : Set Space) (x : ℝ → Space) :=
    ∃ z : ι → ℝ → Space, (∀ᶠ n in (l:Filter ι), ClosedOrbit (F n) (z n) (T n) ∧ ∀ t, z n t∈S) ∧
      ∀ t, Tendsto (fun n => z n t) l (𝓝 (x t))

theorem limitWithin.toOrbit (hx : limitWithin l F T S x) : limitOrbit l F T x := by
  obtain ⟨z,hz,ht⟩ := hx
  exact ⟨z,hz.mono fun _ h => h.1,ht⟩
theorem limitWithin.stays (hx : limitWithin l F T S x) (hc : IsClosed S) (t : ℝ) : x t∈S := by
  obtain ⟨z,hz,ht⟩ := hx
  exact hc.mem_of_tendsto (ht t) (hz.mono fun _ h => h.2 t)

theorem successor_within (hfin : (fixed f).Finite) (C : Local.Coordinates f p)
    (hf : Tendsto F l (𝓝 f)) (ht : Tendsto T l atTop)
    (hx : limitWithin l F T S x) (hx' : Tendsto x atTop (𝓝 p)) :
    ∃ y, limitWithin l F T S y ∧ Trajectory f y ∧ Tendsto y atBot (𝓝 p) := by
  obtain ⟨d,hd,hd'⟩ := Local.no_small C
  obtain ⟨r,hr,hdr,hr'⟩ := isolate (p:=p) hfin hd
  obtain ⟨a,ha⟩ := eventually_atTop.1 (hx'.eventually (Metric.ball_mem_nhds p hr))
  obtain ⟨z,hz',hx⟩ := hx
  have hz := hz'.mono fun _ h => h.1
  have h : ∀ᶠ n in (l:Filter ι), ∃ b, a ≤ b ∧ dist (z n b) p = r ∧
      ∀ t ∈ Icc a b, dist (z n t) p ≤ r := by
    filter_upwards [hz,hf.eventually hd',(hx a).eventually
      (Metric.isOpen_ball.mem_nhds (ha a le_rfl))] with n hn hd'' ha'
    obtain ⟨t,ht'⟩ := hd'' _ _ hn
    exact first_exit hn ha' ⟨t,hdr.trans ht'⟩
  obtain ⟨b,hb⟩ := h.choice
  have hb' := late_exit hf (hz.mono fun _ h => h.toTrajectory.solution) hx ha
    (hb.mono fun _ h => ⟨h.1,h.2.1.ge⟩)
  let w n t := z n (t+b n)
  have hw : ∀ᶠ n in (l:Filter ι), ClosedOrbit (F n) (w n) (T n) :=
    hz.mono (fun n h => h.shift (b n))
  obtain ⟨y,hy,hy'⟩ := Solution.extract (hw.mono fun _ h => h.toTrajectory.solution) hf
  have hy₀ : dist (y 0) p = r := by
    apply tendsto_nhds_unique ((hy' 0).dist tendsto_const_nhds)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hb] with n hn
    simpa [w] using hn.2.1.symm
  have hm : compact f (y 0) ≠ 0 := by
    intro he
    have h := hr' _ ⟨hy.mem 0,he⟩ hy₀.le
    rw [h,dist_self] at hy₀
    exact hr.ne hy₀
  have hy'' : limitOrbit l F T y := ⟨w,hw,hy'⟩
  obtain ⟨q,hq,hq'⟩ := (hy''.ends hf ht hfin).1
  have hqr : dist q p ≤ r := by
    apply le_of_tendsto (hq'.dist tendsto_const_nhds)
    filter_upwards [eventually_le_atBot 0] with t ht'
    apply le_of_tendsto ((hy' t).dist tendsto_const_nhds)
    filter_upwards [hb,hb'.eventually (eventually_ge_atTop (a-t))] with n hn hn'
    exact hn.2.2 _ ⟨by linarith,by linarith⟩
  have hzS : ∀ᶠ n in (l:Filter ι), ClosedOrbit (F n) (w n) (T n) ∧ ∀ t,w n t∈S :=
    (hw.and hz').mono fun n h => ⟨h.1,fun t => h.2.2 (t+b n)⟩
  exact ⟨y,⟨w,hzS,hy'⟩,hy.trajectory hm,(hr' _ hq hqr) ▸ hq'⟩

theorem long_within (hs : SimpleZeros f) (hi : ¬badInfinity f) (hc : IsClosed S)
    (hf : Tendsto F l (𝓝 f)) (ht : Tendsto T l atTop)
    (hz : ∀ᶠ n in (l:Filter ι), ∃ z, ClosedOrbit (F n) z (T n) ∧ ∀ t,z t∈S) :
    ∃ N : Network f, N.knots⊆S := by
  have hfin := simple_finite_fixed hs hi
  have hreg x (hx : limitWithin l F T S x) p (hp : p ∈ fixed f)
      (h : Tendsto x atTop (𝓝 p)) : Nonempty (Local.Coordinates f p) :=
    simple_coordinates hs hi hp (fun e => long_nonfocal hf ht hx.toOrbit h e.focus)
  refine upper_limits (P:=limitWithin l F T S) hfin hreg
    (fun _ h => (h.toOrbit.ends hf ht hfin).2)
    (fun x hx p hp h => successor_within hfin (hreg x hx p hp h).some hf ht hx h)
    ?_ hc (fun _ h => h.stays hc)
  obtain ⟨z,hz⟩ := hz.choice
  obtain ⟨x,_,hx⟩ := Solution.extract (hz.mono fun _ h => h.1.toTrajectory.solution) hf
  exact ⟨x,z,hz,hx⟩

theorem period_within (h₁ : SimpleZeros f) (h₂ : ¬badInfinity f)
    (hS : IsClosed S) (hc : ¬∃ N : Network f, N.knots⊆S) :
    ∃ D : ℝ, ∀ᶠ g in 𝓝 f, ∀ z T, ClosedOrbit g z T → (∀ t,z t∈S) → T < D := by
  have h : ∀ᶠ a : Coeff × ℝ in (𝓝 f ×ˢ atTop), ¬ ∃ z, ClosedOrbit a.1 z a.2 ∧ ∀ t,z t∈S := by
    apply Filter.mem_iff_ultrafilter.mpr
    intro l hl
    exact Ultrafilter.eventually_not.mpr (fun hh => hc
      (long_within h₁ h₂ hS (tendsto_fst.mono_left hl) (tendsto_snd.mono_left hl) hh))
  obtain ⟨P,hP,Q,hQ,h⟩ := eventually_prod_iff.mp h
  obtain ⟨D,hD⟩ := eventually_atTop.mp hQ
  refine ⟨D,hP.mono (fun g hg z T hz hv => ?_)⟩
  exact lt_of_not_ge fun he => h hg (hD T he) ⟨z,hz,hv⟩

end Chambers.Limit
