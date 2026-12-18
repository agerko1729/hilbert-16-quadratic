import LocalSaddle261
import Slow261

/-! First exits of periodic approximants from a neighborhood of
the limiting equilibrium generate an outgoing connection. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers

theorem ClosedOrbit.shift {f : Coeff} {x : ℝ → Space} {T : ℝ} (hx : ClosedOrbit f x T) (s : ℝ) :
    ClosedOrbit f (fun t => x (t+s)) T := by
  refine ⟨hx.toTrajectory.shift s,hx.pos,?_,?_⟩
  · intro t; simpa [add_right_comm] using hx.periodic (t+s)
  · intro a ha b hb he
    rcases lt_trichotomy a b with h|h|h
    · exact (hx.distinct (a:=a+s) (b:=b+s) (by linarith) (by linarith [ha.1,hb.2]) he).elim
    · exact h
    · exact (hx.distinct (a:=b+s) (b:=a+s) (by linarith) (by linarith [hb.1,ha.2]) he.symm).elim

namespace Limit

theorem isolate {p : Space} {S : Set Space} (h : S.Finite) {d : ℝ} (hd : 0 < d) :
    ∃ r, 0 < r ∧ r ≤ d ∧ ∀ q ∈ S, dist q p ≤ r → q = p := by
  have h' : ∀ᶠ x in 𝓝 p, ∀ q ∈ S, x = q → q = p := by
    apply h.eventually_all.mpr
    intro q _
    rcases eq_or_ne p q with he|hn
    · exact Eventually.of_forall (fun _ _ => he.symm)
    · filter_upwards [eventually_ne_nhds hn] with x hx he
      exact (hx he).elim
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp h'
  refine ⟨min d (r/2),lt_min hd (half_pos hr),min_le_left _ _,fun q hq h => ?_⟩
  apply he (show q ∈ Metric.ball p r from ?_) q hq rfl
  exact (h.trans (min_le_right _ _)).trans_lt (half_lt_self hr)

theorem first_exit {f : Coeff} {x : ℝ → Space} {T r a : ℝ} (h : ClosedOrbit f x T)
    {p : Space} (ha : dist (x a) p < r) (ho : ∃ t, r ≤ dist (x t) p) :
    ∃ b, a ≤ b ∧ dist (x b) p = r ∧ ∀ t ∈ Icc a b, dist (x t) p ≤ r := by
  obtain ⟨u,hu⟩ := ho
  obtain ⟨v,hv,hv'⟩ := h.periodic.exists_mem_Ico h.pos u a
  rw [hv'] at hu
  have hc : Continuous (fun t => dist (x t) p) := h.toTrajectory.cont.dist continuous_const
  have hk : IsCompact (Icc a v ∩ {t | dist (x t) p = r}) :=
    isCompact_Icc.inter_right (isClosed_eq hc continuous_const)
  obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc hv.1 hc.continuousOn ⟨ha.le,hu⟩
  obtain ⟨b,⟨hb,hbr⟩,hmin⟩ := hk.exists_isLeast ⟨w,hw,hw'⟩
  refine ⟨b,hb.1,hbr,?_⟩
  intro t ht
  by_contra! hh
  obtain ⟨k,hk,hk'⟩ := intermediate_value_Ioo ht.1 hc.continuousOn ⟨ha,hh⟩
  exact (hk.2.trans_le ht.2).not_ge (hmin ⟨⟨hk.1.le,hk.2.le.trans (ht.2.trans hb.2)⟩,hk'⟩)

variable {ι : Type*} {l : Ultrafilter ι} {f : Coeff} {F : ι → Coeff} {T : ι → ℝ}
  {z : ι → ℝ → Space} {x : ℝ → Space} {p : Space}

theorem late_exit {b : ι → ℝ} {a r : ℝ} (hf : Tendsto F l (𝓝 f))
    (hz : ∀ᶠ n in (l:Filter ι), Solution (F n) (z n))
    (hx : ∀ t, Tendsto (fun n => z n t) l (𝓝 (x t)))
    (ha : ∀ t, a ≤ t → dist (x t) p < r)
    (hb : ∀ᶠ n in (l:Filter ι), a ≤ b n ∧ r ≤ dist (z n (b n)) p) :
    Tendsto b l atTop := by
  apply tendsto_atTop.mpr
  intro d
  by_contra hn
  have hh : ∀ᶠ n in (l:Filter ι), b n ∈ Icc a d := by
    filter_upwards [hb,Ultrafilter.eventually_not.mpr hn] with n h h'
    exact ⟨h.1,(lt_of_not_ge h').le⟩
  obtain ⟨t,ht,ht'⟩ := isCompact_Icc.ultrafilter_le_nhds' (l.map b) hh
  have hs := Solution.moving_time hz hf (show Tendsto b l (𝓝 t) from ht') (hx t)
  exact (ha t ht.1).not_ge (ge_of_tendsto (hs.dist tendsto_const_nhds) (hb.mono fun _ h => h.2))

def limitOrbit (l : Ultrafilter ι) (F : ι → Coeff) (T : ι → ℝ) (x : ℝ → Space) : Prop :=
  ∃ z : ι → ℝ → Space, (∀ᶠ n in (l:Filter ι), ClosedOrbit (F n) (z n) (T n)) ∧
    ∀ t, Tendsto (fun n => z n t) l (𝓝 (x t))

theorem limitOrbit.ends (hx : limitOrbit l F T x) (hf : Tendsto F l (𝓝 f))
    (ht : Tendsto T l atTop) (hfin : (fixed f).Finite) :
    (∃ p ∈ fixed f, Tendsto x atBot (𝓝 p)) ∧ (∃ q ∈ fixed f, Tendsto x atTop (𝓝 q)) := by
  obtain ⟨z,hz,hx⟩ := hx
  have hs := Solution.of_limit (hz.mono fun _ h => h.toTrajectory.solution) hf hx
  obtain ⟨v,hv,hv'⟩ := slow_limit hz ht hx
  exact ⟨hv'.end_bot hv hs hfin,hv'.end_top hv hs hfin⟩

theorem successor_local (hfin : (fixed f).Finite) (C : Local.Coordinates f p)
    (hf : Tendsto F l (𝓝 f)) (ht : Tendsto T l atTop)
    (hx : limitOrbit l F T x) (hx' : Tendsto x atTop (𝓝 p)) :
    ∃ y, limitOrbit l F T y ∧ Trajectory f y ∧ Tendsto y atBot (𝓝 p) := by
  obtain ⟨d,hd,hd'⟩ := Local.no_small C
  obtain ⟨r,hr,hdr,hr'⟩ := isolate (p:=p) hfin hd
  obtain ⟨a,ha⟩ := eventually_atTop.1 (hx'.eventually (Metric.ball_mem_nhds p hr))
  obtain ⟨z,hz,hx⟩ := hx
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
  exact ⟨y,hy'',hy.trajectory hm,(hr' _ hq hqr) ▸ hq'⟩

theorem successor (h₁ : ¬badFinite f) (h₂ : ¬badInfinity f)
    (hf : Tendsto F l (𝓝 f)) (ht : Tendsto T l atTop)
    (hx : limitOrbit l F T x) (hp : p ∈ fixed f) (hx' : Tendsto x atTop (𝓝 p)) :
    ∃ y, limitOrbit l F T y ∧ Trajectory f y ∧ Tendsto y atBot (𝓝 p) := by
  obtain ⟨C⟩ := Local.coordinates h₁ h₂ hp
  exact successor_local (finite_fixed h₁ h₂) C hf ht hx hx'

end Limit
end Chambers
