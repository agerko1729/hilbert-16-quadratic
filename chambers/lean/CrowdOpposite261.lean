import DuplexPortShape261

/-! In a single-direction chart a noncontracting upper
sink orbit forces a unique zero on the opposite side. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open FourCycles (Params)
open FourCycles.One (index Pi level threshold)
open Two (Bay Below)
open Ascend (N)
variable {p : Params} {y : ℝ} {b : FourCycles.Positive.Profile}

theorem small (h : Bay p) (ha : p.A*p.k≤1+p.q) (hy : y<0) : 0≤N p y := by
  have hA := h.A
  have hq := h.q
  have hk := sub_pos.mpr h.lt
  rcases lt_or_ge 1 p.A with hh|hh
  · have he : 4*p.q*N p y = (1+p.q)*(2*p.q*y+(1-p.q)*(p.A-1))^2+
        (1-p.q)*(1+p.q-p.A*(1-p.q))*(p.A*(1+p.q)-(1-p.q)) := by unfold N;ring
    have hv : 0≤1+p.q-p.A*(1-p.q) := sub_nonneg.mpr ha
    have ht : 0<p.A*(1+p.q)-(1-p.q) := by nlinarith only [hh,hq,mul_pos hA hq]
    apply nonneg_of_mul_nonneg_right _ (show 0<4*p.q by positivity)
    rw [he];positivity
  have hv := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hh) hy.le
  rw [N,show (1-p.q)*(p.A-1)*(1+p.q)*y=(1-p.q)*(1+p.q)*((p.A-1)*y) by ring]
  positivity

theorem broad (h : Bay p) (ha : 1+p.q<p.A*p.k) : p.q≤1/3 ∨ threshold p≤p.p := by
  rcases le_or_gt p.q (1/3) with hl|hl
  · exact .inl hl
  right
  unfold threshold Params.k Params.p
  unfold Params.k at ha
  apply (le_div_iff₀ (add_pos zero_lt_one h.A)).mpr
  nlinarith only [ha,hl,mul_lt_mul_of_pos_right hl h.A]

theorem far (h : Bay p) (hb : FourCycles.Positive.Represents p b) (hd : b.d<0)
    (s : FourCycles.Saddle.Flights p) (ha : 1+p.q<p.A*p.k) : 1+index p*p.A<Pi b := by
  obtain ⟨hu,hv⟩ := (FourCycles.One.sink_occupation hb hd s).2.2.2 (broad h ha)
  apply lt_trans _ hv
  rw [FourCycles.One.level_eq h.range h.q h.k,one_div,inv_div]
  have hi : 0 < index p := div_pos h.k h.q
  have hp : p.A*(p.A-index p)<(1+p.A)^2 := by linarith only [h.A,mul_pos h.A hi]
  have hh := mul_lt_mul_of_pos_left hp hi
  rw [←mul_assoc] at hh
  linarith only [(lt_div_iff₀ (sub_pos.mpr hu)).mpr hh]

def denominator (p : Params) := p.k*(1+2*p.q)^2
theorem den_pos (h : Bay p) : 0<denominator p := mul_pos h.k (sq_pos_of_ne_zero h.range.2.2.2)
theorem offset (h : Bay p) (hb : FourCycles.Positive.Represents p b) : 1<4*denominator p*b.u := by
  have ht := mul_neg_of_neg_of_pos h.gap (sq_pos_of_ne_zero h.range.2.2.2)
  rw [hb.u_eq,Params.θ]
  have hv : denominator p*(p.q*(1+p.q)/(p.k*(1+2*p.q)^2))=p.q*(1+p.q) :=
    mul_div_cancel₀ _ (den_pos h).ne'
  unfold denominator at hv ⊢
  linarith only [ht,hv]

theorem estimate (h : Bay p) (hy : y∈Ico (-1) 0) :
    0≤4*(1+y)*N p y+index p*p.A*y^2 := by
  have hn : p.k*p.A*(p.q+(1+p.q)*y)≤N p y := by
    have hh := mul_nonneg (mul_pos h.q (add_pos zero_lt_one h.q)).le (sq_nonneg y)
    have ht := mul_neg_of_pos_of_neg (mul_pos h.k (add_pos zero_lt_one h.q)) hy.2
    unfold N Params.k at *
    linarith only [hh,ht]
  have h₁ := mul_le_mul_of_nonneg_left hn (show 0≤4*(1+y) by linarith only [hy.1])
  have he : 4*(1+y)*(p.k*p.A*(p.q+(1+p.q)*y))+index p*p.A*y^2=
      index p*p.A*(2*p.q+(1+2*p.q)*y)^2 := by
    change _+p.k/p.q*p.A*y^2=p.k/p.q*p.A*_
    field_simp [h.q.ne'];ring
  have ht : 0 < index p := div_pos h.k h.q
  linarith only [he,h₁,mul_nonneg (mul_pos ht h.A).le (sq_nonneg (2*p.q+(1+2*p.q)*y))]

theorem large (h : Bay p) (hb : FourCycles.Positive.Represents p b) (hd : b.d≤0)
    (hs : 1<b.S) (hh : 1+index p*p.A<Pi b) (hy : y∈Ico (-1) 0) :
    index p*p.A*(p.A-y)<(b.ρ-y)*(b.S+y) := by
  have hr : b.ρ≤p.A := hb.A ▸ sub_nonpos.mp hd
  have hv : index p*p.A*p.A<b.ρ*(b.S+y) := by
    rw [Pi,hb.A,lt_div_iff₀ h.A] at hh
    linarith only [hh,hr,mul_le_mul_of_nonneg_left hy.1 b.ρ_pos.le]
  have hw : b.ρ*(p.A-y)≤(b.ρ-y)*p.A := by linarith only [mul_le_mul_of_nonpos_right hr hy.2.le]
  apply lt_of_mul_lt_mul_right _ h.A.le
  linarith only [mul_lt_mul_of_pos_right hv (sub_pos.mpr (hy.2.trans h.A)),
    mul_le_mul_of_nonneg_right hw (show 0≤b.S+y by linarith only [hy.1,hs])]

theorem under (h : Bay p) (hb : FourCycles.Positive.Represents p b) (hd : b.d≤0)
    (hs : 1<b.S) (hh : 1+p.q<p.A*p.k → 1+index p*p.A<Pi b) : Below p := by
  intro y hy
  have hn := den_pos h
  have hx := sq_pos_of_neg hy.2
  have hu := sub_pos.mpr (hy.2.trans h.A)
  have hl := mul_pos (sub_pos.mpr (hy.2.trans b.ρ_pos)) (show 0<b.S+y by linarith only [hs,hy.1])
  rw [Ascend.decomposition h.range hy.2.ne,hb.correction_eq,sub_pos]
  apply (lt_div_iff₀ (mul_pos hn hx)).mpr
  change b.u*(y-b.ρ)*(y+b.S)*(denominator p*y^2)<_
  rcases le_or_gt (p.A*p.k) (1+p.q) with hc|hc
  · have hv := mul_pos (mul_pos b.u_pos hl) (mul_pos hn hx)
    have he := mul_nonneg (mul_nonneg hu.le (show 0≤1+y by linarith only [hy.1])) (small h hc hy.2)
    linarith only [hv,he]
  have he := mul_nonneg hu.le (estimate h hy)
  have hv := mul_lt_mul_of_pos_right (large h hb hd hs (hh hc) hy) hx
  have ht := mul_lt_mul_of_pos_right (offset h hb) (mul_pos hl hx)
  linarith only [he,hv,ht]

theorem below_sink (h : Bay p) (hb : FourCycles.Positive.Represents p b) (hd : b.d<0)
    (hs : 1<b.S) (s : FourCycles.Saddle.Flights p) : Below p :=
  under h hb hd.le hs (far h hb hd s)
end Chambers.Fence.Crowd