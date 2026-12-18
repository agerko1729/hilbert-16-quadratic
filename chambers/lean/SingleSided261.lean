import SingleSight261
open Set
noncomputable section
namespace Chambers.Twin.Branch.Mixed.Gear
open Chambers.Affine Wheel
variable {z : Gear} {K : Set Plane}
private theorem hi : (-1:ℝ)^2=1 := by norm_num
theorem Live.sided (h : z.Live) (hg : Guard z.opposite K)
    (hs : ∀ p∈rim K,vel z.opposite p=0 → det z.opposite p<0)
    {p : Plane} (hp : p∈closure (inner K)) : 0<z.slope p := by
  let a := z.data.swing
  let b := a.rail h.rail.swing.good h.rail.swing.skew hi z.data.β
  rcases (h.sight hg hs hp).eq_or_lt with he|he
  swap;· exact he
  have hf : p.1=z.r*p.2-2 := by unfold slope at he;linarith only [he]
  have hh : 0≤b.L p := by
    rcases hg.closure_cases hp with hp|hp
    · exact (b.positive hg hs hp).le
    exact b.nonneg hg hs hp
  have hk := mul_nonneg h.a.le hh
  have hl : z.a*b.L p=(z.a-z.u)*(z.r*p.2)-2*z.B := by
    simp [b,a,Rail.L,Rail.S,Pair.rail,Pair.swing,data,hf]
    field_simp [h.a.ne'];ring
  rw [hl] at hk
  have hz : z.r*p.2<0 := neg_of_mul_pos_right (by linarith only [hk,h.amp]) (sub_neg.mpr h.scale).le
  have hj : spin z.opposite p=z.v*(4*z.r*p.2-2*(z.u-z.a+z.B+z.r^2)*p.2^2) := by
    rw [spin,z.field h.a.ne']
    simp [wedge,hf,d];ring
  have hw := hg.closed_spin hp
  rw [hj] at hw
  have hh := nonneg_of_mul_nonneg_right hw h.speed
  have hd : 0<z.u-z.a+z.B+z.r^2 := by linarith only [h.scale,h.amp,sq_nonneg z.r]
  linarith only [hh,hz,mul_nonneg hd.le (sq_nonneg p.2)]
end Chambers.Twin.Branch.Mixed.Gear