import ParamIntegral261

/-! Flux across a line segment from a fixed pole to a moving end.
Its variation is the endpoint flux plus the angular speed numerator
times a radial integral of the divergence. This gives a planar
divergence test without assuming a Jordan theorem for polycycles. -/
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Chambers.Flux
open FourCycles (wedge)

def trace (A : Plane →L[ℝ] Plane) := (A (1,0)).1 + (A (0,1)).2

theorem alternating (A : Plane →L[ℝ] Plane) (u v : Plane) :
    wedge u (A v) - wedge v (A u) = trace A * wedge u v := by
  have h (p : Plane) : A p = p.1 • A (1,0) + p.2 • A (0,1) := by
    rw [← map_smul,← map_smul,← map_add]
    congr 1
    ext <;> simp
  rw [h u,h v]
  simp only [wedge,trace,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem wedge_rate {p q : ℝ → Plane} {u v : Plane} {t : ℝ}
    (h : HasDerivAt p u t) (g : HasDerivAt q v t) :
    HasDerivAt (fun r => wedge (p r) (q r)) (wedge u (q t)+wedge (p t) v) t := by
  have h₁ : HasDerivAt (fun t => (p t).1) u.1 t := h.fst
  have h₂ : HasDerivAt (fun t => (p t).2) u.2 t := h.snd
  have g₁ : HasDerivAt (fun t => (q t).1) v.1 t := g.fst
  have g₂ : HasDerivAt (fun t => (q t).2) v.2 t := g.snd
  convert! (h₁.mul g₂).sub (h₂.mul g₁) using 1
  unfold wedge
  ring

def ray (m u : Plane) (s : ℝ) := m + s • u
def kernel (F : Plane → Plane) (m : Plane) (p : Plane × ℝ) :=
  wedge p.1 (F (ray m p.1 p.2))
def flux (F : Plane → Plane) (m u : Plane) := ∫ s in (0:ℝ)..1, kernel F m (u,s)
def div (F : Plane → Plane) (x : Plane) := trace (fderiv ℝ F x)
def mean (F : Plane → Plane) (m u : Plane) := ∫ s in (0:ℝ)..1, s * div F (ray m u s)
def smooth (F : Plane → Plane) (m u : Plane) :=
  ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 F (ray m u s)

variable {F : Plane → Plane} {m u v : Plane} {s : ℝ}

theorem smooth.part (h : smooth F m u) (s) (hs : s ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ 1 (kernel F m) (u,s) := by
  have hr : ContDiff ℝ 1 (fun q : Plane × ℝ => ray m q.1 q.2) := by unfold ray; fun_prop
  have hc := (h s hs).comp (u,s) hr.contDiffAt
  exact (contDiffAt_fst.fst.mul hc.snd).sub (contDiffAt_fst.snd.mul hc.fst)

theorem smooth.cont (h : smooth F m u) : ContinuousAt (flux F m) u :=
  (diff h.part).continuousAt

theorem smooth.div (h : smooth F m u) : ContinuousOn (fun s => s * div F (ray m u s)) (Icc 0 1) := by
  have hr : Continuous (ray m u) := by unfold ray; fun_prop
  have ha : Continuous trace := by unfold trace; fun_prop
  exact fun s hs => (continuousAt_id.mul (ha.continuousAt.comp
    (((h s hs).continuousAt_fderiv one_ne_zero).comp hr.continuousAt))).continuousWithinAt

theorem ray_deriv (m u : Plane) (s : ℝ) : HasDerivAt (ray m u) u s := by
  have h := ((hasDerivAt_id' s).smul_const u).const_add m
  rwa [one_smul] at h

theorem partial_apply (h : ContDiffAt ℝ 1 F (ray m u s))
    (h' : ContDiffAt ℝ 1 (kernel F m) (u,s)) (v : Plane) :
    partialX (kernel F m) (u,s) v = wedge v (F (ray m u s)) +
      s * wedge u (fderiv ℝ F (ray m u s) v) := by
  let z := ray u v
  have hz : z 0 = u := by simp [z,ray]
  have hd : HasDerivAt z v 0 := ray_deriv u v 0
  have hv : HasDerivAt (fun t => ray m (z t) s) (s • v) 0 := (hd.const_smul s).const_add m
  have h₂ := (h.differentiableAt one_ne_zero).hasFDerivAt
  have h₁ := horizontal h'
  rw [← hz] at h₁ h₂
  have he := (h₁.comp_hasDerivAt 0 hd).unique (wedge_rate hd (h₂.comp_hasDerivAt 0 hv))
  simp only [hz,map_smul] at he
  rw [he]
  simp only [wedge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

def total (F : Plane → Plane) (m u v : Plane) (s : ℝ) : ℝ :=
  wedge v (F (ray m u s)) + s * wedge v (fderiv ℝ F (ray m u s) u)

theorem smooth.total_cont (h : smooth F m u) (v : Plane) :
    ContinuousOn (total F m u v) (Icc 0 1) := by
  have hg : Continuous (wedge v) := by unfold wedge; fun_prop
  have hr : Continuous (ray m u) := by unfold ray; fun_prop
  intro s hs
  have hd := ((h s hs).continuousAt_fderiv one_ne_zero).comp hr.continuousAt
  exact ((hg.continuousAt.comp ((h s hs).continuousAt.comp hr.continuousAt)).add
    (continuousAt_id.mul (hg.continuousAt.comp (hd.clm_apply continuousAt_const)))).continuousWithinAt

theorem smooth.total_eval (h : smooth F m u) (v : Plane) :
    (∫ s in (0:ℝ)..1, total F m u v s) = wedge v (F (m+u)) := by
  have hd (s : ℝ) (hs : s ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun r => r * wedge v (F (ray m u r))) (total F m u v s) s := by
    rw [uIcc_of_le zero_le_one] at hs
    have h' := ((h s hs).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s (ray_deriv m u s)
    have hh := (hasDerivAt_id' s).mul (Angle.d_wedge v h')
    rw [one_mul] at hh
    exact hh
  have hi : IntervalIntegrable (total F m u v) volume 0 1 :=
    (h.total_cont v).intervalIntegrable_of_Icc zero_le_one
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp [ray]

theorem smooth.variation (h : smooth F m u) (v : Plane) :
    (∫ s in (0:ℝ)..1, partialX (kernel F m) (u,s)) v =
      wedge v (F (m+u)) + wedge u v * mean F m u := by
  rw [apply_diff h.part]
  have h₁ : IntervalIntegrable (total F m u v) volume 0 1 :=
    (h.total_cont v).intervalIntegrable_of_Icc zero_le_one
  have h₂ : IntervalIntegrable (fun s => wedge u v * (s * Flux.div F (ray m u s))) volume 0 1 :=
    (continuousOn_const.mul h.div).intervalIntegrable_of_Icc zero_le_one
  rw [mean,← h.total_eval v,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add h₁ h₂]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  dsimp only
  rw [partial_apply (h t ht) (h.part t ht)]
  unfold total Flux.div
  linear_combination t * alternating (fderiv ℝ F (ray m u t)) u v

theorem rate {z : ℝ → Plane} {t : ℝ} (hz : HasDerivAt z v t)
    (h : smooth F m (z t - m)) (hpar : wedge v (F (z t)) = 0) :
    HasDerivAt (fun s => flux F m (z s - m)) (wedge (z t - m) v * mean F m (z t - m)) t := by
  have hd := (diff h.part).comp_hasDerivAt t (hz.sub_const m)
  rw [h.variation,show m+(z t-m)= z t by abel,hpar,zero_add] at hd
  exact hd

end Chambers.Flux
