import SingleGear261
open Set
noncomputable section
namespace Chambers.Twin.Branch.Mixed.Gear
open Chambers.Affine Wheel
variable {z : Gear} {K : Set Plane}
def slope (z : Gear) (p : Plane) := p.1+2-z.r*p.2
private theorem hi : (-1:ℝ)^2=1 := by norm_num
theorem Live.sight (h : z.Live) (hg : Guard z.opposite K)
    (hs : ∀ p∈rim K,vel z.opposite p=0 → det z.opposite p<0)
    {p : Plane} (hp : p∈closure (inner K)) : 0≤z.slope p := by
  let a := z.data.swing
  let b := a.rail h.rail.swing.good h.rail.swing.skew hi z.data.β
  by_contra! he
  let t := 2/(2-z.slope p)
  have ht : 0<2-z.slope p := by linarith only [he]
  have hu : 0<t := div_pos (by norm_num) ht
  have hv : t<1 := (div_lt_one ht).mpr (by linarith only [he])
  let q := t • p
  have hq : q∈inner K := by
    intro s hs
    unfold q;rw [smul_smul]
    exact hg.clear_open_chord hp ⟨mul_nonneg hs.1 hu.le,(mul_le_of_le_one_left hu.le hs.2).trans_lt hv⟩
  have hf : q.1=z.r*q.2-2 := by
    have hh : t*(2-z.slope p)=2 := div_mul_cancel₀ _ ht.ne'
    unfold slope at hh
    simp [q];linarith only [hh]
  have hk := mul_pos h.a (b.positive hg hs hq)
  have hl : z.a*b.L q=(z.a-z.u)*(z.r*q.2)-2*z.B := by
    simp [b,a,Rail.L,Rail.S,Pair.rail,Pair.swing,data,hf]
    field_simp [h.a.ne'];ring
  rw [hl] at hk
  have hz : z.r*q.2<0 := neg_of_mul_pos_right (by linarith only [hk,h.amp]) (sub_neg.mpr h.scale).le
  have hj : spin z.opposite q=z.v*(4*z.r*q.2-2*(z.u-z.a+z.B+z.r^2)*q.2^2) := by
    rw [spin,z.field h.a.ne']
    simp [wedge,hf,d];ring
  have hw := hg.closed_spin (subset_closure hq)
  rw [hj] at hw
  have hh := nonneg_of_mul_nonneg_right hw h.speed
  have hd : 0<z.u-z.a+z.B+z.r^2 := by linarith only [h.scale,h.amp,sq_nonneg z.r]
  linarith only [hh,hz,mul_nonneg hd.le (sq_nonneg q.2)]
end Chambers.Twin.Branch.Mixed.Gear