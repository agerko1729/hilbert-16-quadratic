import TestRaw261
import WheelNest261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Tests
open FourCycles
open FourCycles.Perko (Chart)
open Offset (Raw)
open Chambers.Affine
variable {p : Raw} {m : Plane}

def distance (p : Raw) := Real.sqrt ((p.d/p.B)^2+4*p.N/p.B^2)
def r (p : Raw) := (distance p-p.d/p.B)/2
def s (p : Raw) := (distance p+p.d/p.B)/2

theorem resolved (w : (chart p).Roots) : r p=w.r ∧ s p=w.s := by
  have hb : p.B ≠ 0 := w.B_ne
  have ha : p.d/p.B=w.s-w.r := by
    apply (div_eq_iff hb).mpr
    simpa [chart,mul_comm] using w.sum
  have hu : 4*p.N/p.B^2=4*w.s*w.r := by
    apply (div_eq_iff (pow_ne_zero 2 hb)).mpr
    have he : (1+2*p.q)*p.g=p.B*w.s*w.r := w.prod
    unfold Raw.N; linear_combination 4*p.B*he
  have hx : distance p=w.r+w.s := by
    rw [distance,ha,hu,show (w.s-w.r)^2+4*w.s*w.r=(w.r+w.s)^2 by ring,
      Real.sqrt_sq (add_pos w.hr w.hs).le]
  simp only [r,s,hx,ha]
  constructor <;> ring

def excess (p : Raw) :=
  -(1+p.q)*(p.B*r p)^2+(1+2*p.q)^2*(p.j-p.e*s p-p.C*s p*r p)

theorem excess_sign (w : (chart p).Roots) : excess p<0 ↔ w.params.β < w.params.C := by
  obtain ⟨hr,hs⟩ := resolved w
  have hb : p.B ≠ 0 := w.B_ne
  have hq : 1+2*p.q ≠ 0 := w.P_ne
  have hp : 0<1+w.params.A := add_pos zero_lt_one (div_pos w.hr w.hs)
  have hv := w.hs.ne'
  have he : excess p=(w.params.R (-1)-(1+w.params.A)*w.params.C)*((1+2*p.q)*p.B*w.s)^2 := by
    rw [excess,hr,hs]
    simp only [Params.R,Params.xNull,Chart.Roots.params,chart]
    have hq' : 1+p.q*2 ≠ 0 := by simpa [mul_comm] using hq
    field_simp; ring
  let a := ((1+2*p.q)*p.B*w.s)^2
  have ha : 0 < a := sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero hq hb) hv)
  rw [he,Params.β,div_lt_iff₀ hp]
  constructor
  · intro e; linarith only [neg_of_mul_neg_left e ha.le]
  intro e
  exact mul_neg_of_neg_of_pos (by linarith) ha

def cone (p : Raw) : Prop := 0<p.N ∧
  ((p.q<0 ∧ p.B<0 ∧ p.B^2+4*(1-p.q)*p.C<0) ∨
    (0<p.q ∧ p.q<1 ∧ 0<p.C ∧ 0<p.B ∧ excess p < 0))

theorem tested (h : cone p) (he : vel p.make m = 0) (hp : 0 < m.2) :
    Signed (field p.make) m (-1) := by
  obtain ⟨w⟩ := roots h.1
  rw [←field_eval,spec] at he
  rw [spec]
  have hu := w.change.equilibrium he
  have hv := Roots.mot w hp
  rcases h.2 with ⟨hq,hb,ha⟩|⟨hq,hq',ha,hb,ht⟩
  · have hh : w.params.oneDirection := by
      refine ⟨div_pos w.hr w.hs,.inl hq,?_,?_⟩
      · intro e
        change p.q = -(1/2) at e
        have h : 1+2*p.q ≠ 0 := w.P_ne
        apply h; linarith
      change 1+4*(1-p.q)*(p.C/p.B^2)<0
      have hB : p.B ≠ 0 := w.B_ne
      rw [show 1+4*(1-p.q)*(p.C/p.B^2) = (p.B^2+4*(1-p.q)*p.C)/p.B^2 by field_simp]
      exact div_neg_of_neg_of_pos ha (sq_pos_of_ne_zero hB)
    have hh := Roots.back w one_ne_zero (one hh hq hu hv)
    exact hh.rescale (by simpa [chart] using hb)
  have hh : w.params.indefinite :=
    ⟨div_pos w.hr w.hs,div_pos ha (sq_pos_of_ne_zero w.B_ne),hq,hq'⟩
  have hk : w.params.C ≤ w.params.θ := by
    have hc := hh.2.2
    have hd := sub_pos.mpr hc.2
    have hu := hc.1
    unfold Params.θ Params.k
    exact le_add_of_nonneg_right (by positivity)
  have hz := three hh (((excess_sign w).mp ht).le.trans hk) hu hv
  exact (Roots.back w (by norm_num) hz).rescale (by simpa [chart] using hb)

end Chambers.Tests
