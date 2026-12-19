import AscendValeStream261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

namespace Scalar
variable {A u x y k i : ℝ} {T : ℝ→ℝ}

theorem pond (hA : 0<A) (hu : A<u) (hi : 0 ≤ i)
    (ht : ∀ y,0<y→ContDiffAt ℝ 2 T y) (hz : 0≤T A)
    (hm : StrictMonoOn (fun y=>T y/y) (Ioi 0)) (k : ℝ) :
    ∃ L : ℝ, ∃ V : ℝ→ℝ, V A=0 ∧ V u=0 ∧ 0<deriv V u ∧
      (∀ y∈Ioo 0 A,0<V y) ∧ (∀ y∈Ioo A u,V y<0) ∧
      ∀ y,0<y→ ContDiffAt ℝ 2 V y ∧ HasDerivAt V (k/y*V y+L*T y-(y+i)) y := by
  let E := fun y=>y+i
  let a := channel A k T
  let b := channel A k E
  have he (y) (_hy : 0<y) : ContDiffAt ℝ 2 E y := by unfold E;fun_prop
  have ha (y) (hy : 0<y) : HasDerivAt a (T y/air k y) y := channel_D hA ht hy
  have hb (y) (hy : 0<y) : HasDerivAt b (E y/air k y) y := channel_D hA he hy
  have hU := hA.trans hu
  have h1 : 0<a u := by
    rw [←show a A=0 from channel_start]
    apply stream_up ha hA hu
    intro y hy
    have hy' := hA.trans hy.1
    have hh := (div_nonneg hz hA.le).trans_lt (hm hA hy' hy.1)
    exact div_pos ((div_pos_iff_of_pos_right hy').mp hh) (air_pos k y)
  have h2 : 0<b u := by
    rw [←show b A=0 from channel_start]
    exact stream_up hb hA hu (fun y hy=>div_pos (add_pos_of_pos_of_nonneg (hA.trans hy.1) hi) (air_pos k y))
  let L := b u/a u
  have hl : 0<L := div_pos h2 h1
  let B := fun y=>L*T y-(y+i)
  let W := fun y=>L*a y-b y
  have hw (y : ℝ) (hy : 0<y) : HasDerivAt W (B y/air k y) y := by
    convert ((ha y hy).const_mul L).sub (hb y hy) using 1;unfold E B;ring
  have h0 : W A=0 := by simp [W,a,b,channel_start]
  have h3 : W u=0 := by simp only [W,L,div_mul_cancel₀ _ h1.ne',sub_self]
  have hyes : StrictMonoOn (fun y=>B y/y) (Ioi 0) := by
    intro x hx y hy hxy
    change 0<x at hx;change 0<y at hy
    have hv := mul_lt_mul_of_pos_left (hm hx hy hxy) hl
    have hh : i/y ≤ i/x := by gcongr
    change (L*T x-(x+i))/x < (L*T y-(y+i))/y
    simp only [sub_div,add_div,div_self hx.ne',div_self hy.ne',mul_div_assoc]
    exact lt_of_lt_of_le (sub_lt_sub_right hv _) (sub_le_sub_left (add_le_add_right hh _) _)
  obtain ⟨n,hn,hN⟩ := exists_hasDerivAt_eq_zero hu
    (fun y hy=>(hw y (hA.trans_le hy.1)).continuousAt.continuousWithinAt) (h0.trans h3.symm)
    (fun y hy=>hw y (hA.trans hy.1))
  have hp := hA.trans hn.1
  have hN : B n/n=0 := by rw [(div_eq_zero_iff.mp hN).resolve_right (air_pos k n).ne',zero_div]
  have low (z : ℝ) (hx : 0<z) (hy : z<n) : B z/air k z<0 := by
    have he : B z/z<0 := (hyes hx hp hy).trans_eq hN
    exact div_neg_of_neg_of_pos (by linarith only [(div_lt_iff₀ hx).mp he]) (air_pos k z)
  have high (z : ℝ) (hy : n<z) : 0<B z := by
    have he : 0<B z/z := hN.symm.trans_lt (hyes hp (hp.trans hy) hy)
    exact (div_pos_iff_of_pos_right (hp.trans hy)).mp he
  let V := fun y=>air k y*W y
  have hV : V u=0 := by simp [V,h3]
  have hd (y : ℝ) (hy : 0<y) : HasDerivAt V (k/y*V y+L*T y-(y+i)) y := by
    convert (air_D (k:=k) hy).mul (hw _ hy) using 1;unfold V B;field_simp [(air_pos k y).ne'];ring
  refine ⟨L,V,by simp [V,h0],hV,?_,?_,?_,?_⟩
  · rw [(hd u hU).deriv,hV,mul_zero,zero_add];exact high u hn.2
  · intro y hy
    apply mul_pos (air_pos k y)
    rw [←h0]
    exact stream_down hw hy.1 hy.2 (fun z hz=>low z (hy.1.trans hz.1) (hz.2.trans hn.1))
  · intro y hy
    apply mul_neg_of_pos_of_neg (air_pos k y)
    rcases le_total y n with hv|hv
    · rw [←h0]
      exact stream_down hw hA hy.1 (fun z hz=>low z (hA.trans hz.1) (hz.2.trans_le hv))
    rw [←h3]
    exact stream_up hw (hA.trans hy.1) hy.2 (fun z hz=>div_pos (high z (hv.trans_lt hz.1)) (air_pos k z))
  intro y hy
  exact ⟨(air_C hy).mul ((contDiffAt_const.mul (channel_C hA ht hy)).sub (channel_C hA he hy)),hd y hy⟩
end Scalar
end Chambers.Ascend.Basin.Vale
