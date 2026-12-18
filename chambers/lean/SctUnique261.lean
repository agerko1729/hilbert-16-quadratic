import SctBranch261
import SctGap261

/-! A strong neutral return with common signed curvature and a
stable two-cycle upper bound cannot coexist with another orbit. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct
open FourCycles (Plane launch markRay rayReturn Surrounds ReturnAt)
open FourCycles.DoubleParams (SelfHit)
open FourCycles.Perko.Chart
variable {p : RChart} {m : Plane} {x y s : ℝ} {G H : Set Plane}

def nearBound (p : RChart) (m : Plane) :=
  ∀ᶠ t in 𝓝 (0:ℝ), (p.tipped t).field.trace m≠0 ∧ ((p.tipped t).field.nest m).encard≤2

def window (p : RChart) (m : Plane) (s : ℝ) (V : Set ℝ) :=
  {z : ℝ×ℝ | z.2∈V ∧ FourCycles.Confinement.HasRay (p.tipped (s*z.1)).field m z.2}

theorem Hit.window (h : Hit p m x) (s : ℝ) {V : Set ℝ} (hv : V∈𝓝 x) :
    Sct.window p m s V∈𝓝 ((0:ℝ),x) :=
  inter_mem (continuousAt_snd.preimage_mem_nhds hv) (h.regular s).2

theorem hits (hs : s≠0) {t r : ℝ} {V : Set ℝ}
    (hv : (t,r)∈window p m s V) (hr : gap p m s (t,r)=0) :
    r∈Ascend.hits (p.tipped (s*t)).field m :=
  ⟨hv.2,(mul_eq_zero.mp hr).resolve_left hs⟩

theorem good_hit (he : p.field.eval m=0) (hm : 0<m.2) (h : x∈Ascend.hits p.field m) :
    m∈p.field.good := by
  have hv := h.1.hit
  rw [show rayReturn p.field m x=x from sub_eq_zero.mp h.2] at hv
  obtain ⟨L,_,hi,_⟩ := hit_loop he hm h.1.pos hv
  exact FourCycles.enclosed_good hi he

theorem equal_hit (hb : nearBound p m) (hs : s≠0) (hc : curvature p m s)
    (h : Hit p m x) (hd : deriv (rayReturn p.field m) x=1) (k : Hit p m y) : x=y := by
  by_contra hn
  obtain ⟨V,W,hV,hW,hvw⟩ := t2_separation_nhds hn
  have h₀ := (h.slope hs).1.mpr hd
  have hl := open_fold (h.window s hV) (h.regular s).1 (h.at_zero s) (h.increases hs)
    h₀ (h.fold hs hc h₀)
  have hr := open_hit (k.window s hW) (k.regular s).1 (k.at_zero s) (k.increases hs)
    (k.fold hs hc)
  have ht : Tendsto (fun t : ℝ => s*t) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Continuous (fun t : ℝ => s*t) by fun_prop).tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t,⟨a,b,hab,h₁,h₂,h₃,h₄⟩,⟨c,h₅,h₆⟩,htr,hmax⟩ :=
    (hl.and (hr.and (ht.eventually hb))).exists
  have ha := hits hs h₁ h₂
  have hb := hits hs h₃ h₄
  have hc := hits hs h₅ h₆
  have hg := good_hit ((p.tipped_stationary _ _).mpr h.zero) h.upper ha
  have hm := (Ascend.hit_count hg (p.tipped (s*t)).hor_T htr).trans hmax
  have hv (r : ℝ) (hr : r∈V) : r≠c := fun e => disjoint_left.mp hvw (e ▸ hr) h₅.1
  have hn : ({a,b,c} : Set ℝ).encard=3 := encard_eq_three.mpr
    ⟨a,b,c,hab.ne,hv _ h₁.1,hv _ h₃.1,rfl⟩
  have hk : {a,b,c} ⊆ Ascend.hits (p.tipped (s*t)).field m :=
    insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  have h := (encard_mono hk).trans hm
  rw [hn] at h
  norm_num at h

theorem unique_fold (hb : nearBound p m) (hs : s≠0) (hc : curvature p m s)
    (he : p.field.eval m=0) (hm : 0<m.2) {P : ℝ → ℝ} {r : ℝ}
    (hi : Surrounds G m) (hr : ReturnAt p.field G P r) (hn : deriv P r=1) :
    ∃ x, Hit p m x ∧ deriv (rayReturn p.field m) x=1 ∧ launch m x∈G ∧
      ∀ H, p.field.PeriodicOrbit H → Surrounds H m → G=H := by
  obtain ⟨x,_,hx,hv⟩ := FourCycles.Confinement.launches hr.1 hi
  have ha := hv true
  have h : Hit p m (x true) := ⟨he,hm,hx,selfHit he hx hr.1 hi ha⟩
  have hd := ((ray_at he hm hx hr.1 ha h.hit).deriv_eq hr).trans hn
  refine ⟨_,h,hd,ha,?_⟩
  intro H ho hw
  obtain ⟨y,_,hy,hy'⟩ := FourCycles.Confinement.launches ho hw
  have hj := hy' true
  have k : Hit p m (y true) := ⟨he,hm,hy,selfHit he hy ho hw hj⟩
  rw [←equal_hit hb hs hc h hd k] at hj
  exact hr.1.eq_of_mem ho ha hj

end Chambers.Sct
