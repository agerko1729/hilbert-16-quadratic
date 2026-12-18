import DuplexOrder261

/-! To stay in the half-plane of nonnegative added constants,
compare both the intercept and the intercept of its tangent.
They agree on critical radii and both increase with the drive. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Two.Crest
open Ascend.Motion (col col_reg)
variable {J : Plane → ℝ} {x t s L R u : ℝ} {z : Plane}

abbrev time (J : Plane → ℝ) := col J (0,1)
def tangent (J : Plane → ℝ) (x : ℝ) (z : Plane) := J z-(z.1-x)*radial J z
abbrev cut (J : Plane → ℝ) (t : ℝ) (x : ℝ) := J (x,t)
theorem td (h : AnalyticAt ℝ J z) : HasDerivAt (fun t => J (z.1,t)) (time J z) z.2 :=
  h.differentiableAt.hasFDerivAt.comp_hasDerivAt z.2 ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
theorem smooth_tangent (h : AnalyticAt ℝ J z) (x : ℝ) : AnalyticAt ℝ (tangent J x) z :=
  h.sub ((analyticAt_fst.sub analyticAt_const).mul (col_reg h _))
theorem equal_tangent (h : AnalyticAt ℝ J (x,t)) : time (tangent J x) (x,t)=time J (x,t) := by
  have he : (fun y => tangent J x (x,y))=(fun y => J (x,y)) := by simp [tangent]
  have hf := td (smooth_tangent h x)
  rw [he] at hf
  exact hf.unique (td h)

def Reg (J : Plane → ℝ) (x t : ℝ) (z : Plane) :=
  AnalyticAt ℝ J z ∧ 0<time J z ∧ 0<time (tangent J x) z ∧
  (0<d2 J (x,t) → 0<d2 J z) ∧ (d2 J (x,t)<0 → d2 J z<0) ∧
  (d2 J (x,t)=0 → 0<d3 J z)

theorem regular (h : AnalyticAt ℝ J (x,t)) (hp : 0<time J (x,t))
    (h₃ : d2 J (x,t)=0 → 0<d3 J (x,t)) : ∀ᶠ z in 𝓝 (x,t),Reg J x t z := by
  have h₂ : AnalyticAt ℝ (d2 J) (x,t) := col_reg (col_reg h _) _
  have hv : ∀ᶠ z in 𝓝 (x,t),(0<d2 J (x,t) → 0<d2 J z) ∧
      (d2 J (x,t)<0 → d2 J z<0) ∧ (d2 J (x,t)=0 → 0<d3 J z) := by
    rcases lt_trichotomy (d2 J (x,t)) 0 with ha|ha|ha
    · filter_upwards [h₂.continuousAt.eventually_mem (Iio_mem_nhds ha)] with z hz
      exact ⟨fun hh => (ha.not_gt hh).elim,fun _ => hz,fun hh => (ha.ne hh).elim⟩
    · filter_upwards [(col_reg h₂ _).continuousAt.eventually_mem (Ioi_mem_nhds (h₃ ha))] with z hz
      exact ⟨fun hh => (hh.ne' ha).elim,fun hh => (hh.ne ha).elim,fun _ => hz⟩
    filter_upwards [h₂.continuousAt.eventually_mem (Ioi_mem_nhds ha)] with z hz
    exact ⟨fun _ => hz,fun hh => (ha.not_gt hh).elim,fun hh => (ha.ne' hh).elim⟩
  have ht : 0<time (tangent J x) (x,t) := (equal_tangent h).symm ▸ hp
  filter_upwards [h.eventually_analyticAt,(col_reg h _).continuousAt.eventually_mem (Ioi_mem_nhds hp),
    (col_reg (smooth_tangent h x) _).continuousAt.eventually_mem (Ioi_mem_nhds ht),hv] with z ha hb hc hd
  exact ⟨ha,hb,hc,hd⟩

def Level (J : Plane → ℝ) (x t L R u : ℝ) := ∀y∈Icc L R,Reg J x t (y,u)

theorem Level.draw (h : Level J x t L R u) : Draw (cut J u) (cut (radial J) u) (cut (d2 J) u) L R :=
  ⟨fun _ hy => drv (h _ hy).1,fun _ hy => drv (col_reg (h _ hy).1 _)⟩
theorem Level.trend (h : Level J x t L R u) : Trend (cut (d2 J) u) L R (d2 J (x,t)=0) := by
  rcases lt_trichotomy (d2 J (x,t)) 0 with ha|ha|ha
  · exact .inr (.inl (fun y hy => (h _ hy).2.2.2.2.1 ha))
  swap
  · exact .inl (fun y hy => (h _ hy).2.2.2.1 ha)
  refine .inr (.inr ⟨ha,fun a ha' b hb' hab => ?_⟩)
  obtain ⟨v,hv,he⟩ := mean (f:=cut (d2 J) u) (g:=cut (d3 J) u)
    (fun y hy => drv (col_reg (col_reg (h y hy).1 _) _)) ha'.1 hb'.2 hab
  exact sub_pos.mp (he.symm ▸ mul_pos (sub_pos.mpr hab) ((h v ⟨ha'.1.trans hv.1.le,hv.2.le.trans hb'.2⟩).2.2.2.2.2 ha))

theorem Level.unique (h : Level J x t L R t) (hx : x∈Ioo L R) (he : radial J (x,t)=0)
    (hy : u∈Icc L R) (hu : radial J (u,t)=0) : u=x := by
  by_contra hh
  have hk := Ioo_subset_Icc_self hx
  have hv : ∃v∈Icc L R,v≠x ∧ d2 J (v,t)=0 := by
    rcases lt_or_gt_of_ne hh with ha|ha
    · obtain ⟨v,hv,hd⟩ := mean h.draw.second hy.1 hk.2 ha
      change radial J (x,t)-radial J (u,t)=(x-u)*d2 J (v,t) at hd
      rw [he,hu,sub_self] at hd
      exact ⟨v,⟨hy.1.trans hv.1.le,hv.2.le.trans hk.2⟩,hv.2.ne,
        (mul_eq_zero.mp hd.symm).resolve_left (sub_pos.mpr ha).ne'⟩
    obtain ⟨v,hv,hd⟩ := mean h.draw.second hk.1 hy.2 ha
    change radial J (u,t)-radial J (x,t)=(u-x)*d2 J (v,t) at hd
    rw [he,hu,sub_self] at hd
    exact ⟨v,⟨hk.1.trans hv.1.le,hv.2.le.trans hy.2⟩,hv.1.ne',
      (mul_eq_zero.mp hd.symm).resolve_left (sub_pos.mpr ha).ne'⟩
  obtain ⟨v,hv,hh',hd⟩ := hv
  rcases h.trend with ha|ha|⟨hb,ha⟩
  · exact (ha _ hv).ne' hd
  · exact (ha _ hv).ne hd
  exact hh' (ha.injOn hv hk (hd.trans hb.symm))

end Chambers.Fence.Two.Crest