import CrowdCarry261
/-! Between a strict node and a nonnegative-trace saddle,
the force at the lower damping root is nonpositive. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Offset (Raw)
open FourCycles (DoubleParams)
open FourCycles.Perko.Chart (BothRoots)
open Tests (chart)
variable {p : Raw} {w : Binest.Data} {t : ℝ} {m : Plane}

theorem trace_at (a : BothRoots (chart p)) (hz : vel p.make m=0) :
    tr p.make m*m.2=p.B*(m.2-a.r)*(m.2-a.s) := by
  have he := (rectangular _).xy hz
  change m.1*m.2= -p.g at he
  have hu := a.sum
  have hv := a.prod
  change p.d= -p.B*(a.r+a.s) at hu
  change (1+2*p.q)*p.g= -p.B*a.r*a.s at hv
  simp [tr,Raw.make]
  linear_combination (1+2*p.q)*he+m.2*hu-hv

theorem trace_range (a : BothRoots (chart p)) (hz : vel p.make m=0) (hy : 0<m.2)
    (hb : p.B<0) : 0≤tr p.make m ↔ m.2∈Icc a.r a.s := by
  have he := trace_at a hz
  constructor
  · intro ht
    have hh : (m.2-a.r)*(m.2-a.s)≤0 := by
      by_contra! he'
      linarith only [he,mul_neg_of_neg_of_pos hb he',mul_nonneg ht hy.le]
    rcases mul_nonpos_iff.mp hh with h|h <;> constructor <;> linarith only [h.1,h.2,a.hrs]
  intro h
  apply nonneg_of_mul_nonneg_left _ hy
  rw [he]
  exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hb.le (sub_nonneg.mpr h.1)) (sub_nonpos.mpr h.2)

theorem first_force (a : BothRoots (chart p)) :
    a.params.R 1=(-p.B*a.r)⁻¹^2*(vel p.make (-p.g/a.r,a.r)).1 := by
  let z : Plane := (-p.g/a.r,a.r)
  have hp : 1+2*p.q≠0 := a.P_ne
  have hb : p.B≠0 := a.B_ne
  have hr := a.hr.ne'
  have hv := a.prod
  change (1+2*p.q)*p.g= -p.B*a.r*a.s at hv
  have he : a.matrix.apply z=(-a.params.chart.g,1) := by
    ext <;> simp [z,BothRoots.matrix,FourCycles.Perko.Mat.apply,BothRoots.params,DoubleParams.chart,chart,hr]
    field_simp
    linear_combination -hv
  have hh := congrArg Prod.fst (a.velocity z)
  rw [he,←Tests.spec,field_eval] at hh
  have hn : a.params.R 1=(a.params.field.eval (-a.params.chart.g,1)).1 := by
    simp [DoubleParams.R,FourCycles.Perko.Chart.R,FourCycles.Field.eval,DoubleParams.field]
  rw [hn,hh]
  simp [z,BothRoots.matrix,FourCycles.Perko.Mat.apply,chart];ring

theorem Roots.force_between (h : Roots w) {r : ℝ} (hr : 0<r) (hu : w.y.2≤r) (hv : r≤w.x.2) :
    (vel (w.F t) (-1/r,r)).1≤0 := by
  have hy : 1/(-w.Y)≤r := by simpa [Binest.Data.y,Chart.pt,neg_div,div_neg] using hu
  have hx : r≤1/w.X := by simpa [Binest.Data.x,Chart.pt] using hv
  have ha := (div_le_iff₀ (neg_pos.mpr h.Y)).mp hy
  have hb := (le_div_iff₀ h.X).mp hx
  have hc : 0≤1-w.A*r := by linarith only [hb,mul_lt_mul_of_pos_right h.ax hr]
  have hd : 0≤1-w.X*r := by linarith only [hb]
  have he : 1+w.Y*r≤0 := by linarith only [ha]
  have hf : 0≤1+w.B*r := by linarith only [mul_pos h.B hr]
  have hk : (vel (w.F t) (-1/r,r)).1*r^2=w.q*(1-w.A*r)*(1-w.X*r)*(1+w.B*r)*(1+w.Y*r) := by
    simp [vel,hom,Binest.Data.F,Binest.Data.chart,Raw.make,Binest.Data.C,Binest.Data.D,Binest.Data.E,Binest.Data.J]
    field_simp
    ring
  exact nonpos_of_mul_nonpos_left (hk.trans_le
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg (mul_nonneg h.lo.le hc) hd) hf) he)) (sq_pos_of_pos hr)
end Chambers.Fence.Crowd
