/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Local copy of ChamberSplitBound.lean from the manuscript archive.
   Only imports have been renamed. -/
import StrandRefCoercive261

/- An opposite nullcline zero and one nonrepelling periodic orbit
   bound the damping ratio in both mechanical charts. -/
namespace ChamberSplitBound
open Set FourCycles ChamberCoercive
noncomputable section

def M (q : ℝ) := 1/k q+1/q+1
def ε (q : ℝ) := 1/(4*C q)
def cutoff (q θ₀ : ℝ) := (8*M q*C q/min 1 θ₀)^q⁻¹

variable {q A θ₀ : ℝ} {p : Params}

private theorem stays {f : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hc : ContinuousOn f (Icc 0 b)) (h0 : 0 < f 0)
    (hd : ∀ x ∈ Ioo 0 b, 0 < f x → ∃ u : ℝ, HasDerivAt f u x ∧ 0 ≤ u) :
    0 < f b := by
  by_contra! bad
  have hf : IsCompact (Icc 0 b ∩ f ⁻¹' Iic 0) :=
    isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨a,⟨ha,hfa⟩,hmin⟩ := hf.exists_isLeast ⟨b,⟨hb,le_rfl⟩,bad⟩
  have hp (x : ℝ) (hx : x ∈ interior (Icc 0 a)) :
      ∃ u : ℝ, HasDerivAt f u x ∧ 0 ≤ u := by
    rw [interior_Icc] at hx
    apply hd x ⟨hx.1,hx.2.trans_le ha.2⟩
    by_contra! h
    exact hx.2.not_ge (hmin ⟨⟨hx.1.le,hx.2.le.trans ha.2⟩,h⟩)
  have hh : MonotoneOn f (Icc 0 a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 a) (hc.mono (Icc_subset_Icc_right ha.2))
    · intro x hx
      obtain ⟨_,hd,_⟩ := hp x hx
      exact hd.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨_,hd,h⟩ := hp x hx
      rw [hd.deriv]
      exact h
  exact (h0.trans_le (hh ⟨le_rfl,ha.1⟩ ⟨ha.1,le_rfl⟩ ha.1)).not_ge hfa

/-- Comparison of the returning speeds requires no derivative at the
section or at the turn. We differentiate the kinetic energies. -/
theorem inner_speed {W : ℝ → ℝ} (s : Excursion.Flight W) {B : ℝ}
    (hB : 0 ≤ B) (hw : ∀ x ∈ Ioo 0 s.h, W x ≤ (x+B)/4) :
    s.n.speed 0 ≤ B/2 := by
  by_contra! bad
  let f := fun x => s.n.speed x^2/2 - (x+B)^2/8
  have hc : ContinuousOn f (Icc 0 s.h) :=
    ((s.n.cont.pow 2).div_const 2).sub (((continuousOn_id.add continuousOn_const).pow 2).div_const 8)
  have h0 : 0 < f 0 := by dsimp [f]; nlinarith only [bad,hB]
  have hh : 0 < f s.h := by
    apply stays s.h_pos.le hc h0
    intro x hx h
    have hd := (s.n.energy x hx).sub ((((hasDerivAt_id x).add_const B).pow 2).div_const 8)
    refine ⟨_,hd,?_⟩
    dsimp [f] at h
    have hv : (x+B)/2 ≤ s.n.speed x := by
      nlinarith only [h,s.n.pos x hx,hx.1,hB]
    simp only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    linarith only [hv,hw x hx]
  dsimp [f] at hh
  rw [s.n_rest] at hh
  nlinarith only [hh,sq_nonneg (s.h+B)]

theorem outer_speed {W : ℝ → ℝ} (s : Excursion.Flight W) {δ : ℝ}
    (hδ : 0 < δ) (hh : δ ≤ s.h) (hw : ∀ x ∈ Ioo 0 δ, 2*δ ≤ W x) :
    δ ≤ s.n.speed 0 := by
  by_contra! bad
  let f := fun x => (δ-x)^2/2 - s.n.speed x^2/2
  have hc : ContinuousOn f (Icc 0 δ) :=
    (((continuousOn_const.sub continuousOn_id).pow 2).div_const 2).sub
      (((s.n.cont.mono (Icc_subset_Icc_right hh)).pow 2).div_const 2)
  have h0 : 0 < f 0 := by dsimp [f]; nlinarith only [bad,s.n_pos]
  have he : 0 < f δ := by
    apply stays hδ.le hc h0
    intro x hx h
    have hx' : x ∈ Ioo 0 s.h := ⟨hx.1,hx.2.trans_le hh⟩
    have hd := (((hasDerivAt_const x δ).sub (hasDerivAt_id x)).pow 2).div_const 2
    refine ⟨_,hd.sub (s.n.energy x hx'),?_⟩
    dsimp [f] at h
    have hv : s.n.speed x ≤ δ-x := by
      nlinarith only [h,s.n.pos x hx',hx.2]
    simp only [Pi.sub_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    linarith only [hv,hw x hx,hx.1]
  dsimp [f] at he
  nlinarith only [he,sq_nonneg (s.n.speed δ)]


private theorem constants (hq : 0 < q) (hq' : q < 1/3) :
    1 < m q ∧ m q < M q ∧ 1/q < M q ∧ 0 < c q ∧
    16 < C q ∧ 0 < ε q ∧ ε q < 1 ∧ ε q < c q := by
  have hk : 0 < k q := by unfold k; linarith only [hq']
  have hm : 1 < m q := by rw [m,lt_div_iff₀ hq,k]; linarith only [hq']
  have hM : 1/q < M q := by unfold M; linarith only [one_div_pos.mpr hk]
  have hmM : m q < M q := by
    refine lt_trans ?_ hM
    rw [m,div_lt_div_iff_of_pos_right hq,k]
    linarith only [hq]
  have hm' : 0 < m q := by linarith only [hm]
  have hc : 0 < c q := by unfold c U; positivity
  have hC : 16 < C q := by unfold C; linarith only [div_pos (show (0:ℝ) < 4 by norm_num) hc]
  have h4 : 0 < 4*C q := by linarith only [hC]
  refine ⟨hm,hmM,hM,hc,hC,one_div_pos.mpr h4,?_,?_⟩
  · rw [ε,div_lt_iff₀ h4]; linarith only [hC]
  · rw [ε,div_lt_iff₀ h4,C]
    field_simp
    linarith only [hc]

private theorem powU (hk : 0 < k q) (hA : 0 < A) : (U q A)^(k q) = A :=
  Real.rpow_inv_rpow hA.le hk.ne'

private theorem eqU (hk : 0 < k q) (hA : 0 < A) : U q A = A*A^(q/k q) := by
  unfold U
  rw [show (k q)⁻¹ = 1+q/k q by field_simp [hk.ne']; unfold k; ring,
    Real.rpow_add hA, Real.rpow_one]

/-- A single cutoff implies all three large-ratio thresholds. -/
theorem thresholds (hq : 0 < q) (hq' : q < 1/3) (ht : 0 < θ₀)
    (bad : cutoff q θ₀ ≤ A) :
    Large q A ∧ 2*M q ≤ ε q*min 1 θ₀*A^q ∧ A^q ≤ A^(q/k q) := by
  obtain ⟨hm,hmM,hM,hc,hC,he,_,_⟩ := constants hq hq'
  have hM1 : 1 < M q := hm.trans hmM
  have hC0 : 0 < C q := by linarith only [hC]
  have hM0 : 0 < M q := by linarith only [hM1]
  have hd : 0 < min 1 θ₀ := lt_min zero_lt_one ht
  have hd1 := min_le_left 1 θ₀
  have h8 : 8*M q ≤ 8*M q*C q := by nlinarith only [hM1,hC]
  have hB : 8*M q*C q ≤ 8*M q*C q/min 1 θ₀ :=
    (le_div_iff₀ hd).mpr (by simpa using
      mul_le_mul_of_nonneg_left hd1 (show 0 ≤ 8*M q*C q by positivity))
  have hB1 : 1 < 8*M q*C q/min 1 θ₀ := by linarith only [h8,hB,hM1]
  have hq1 : q ≤ 1 := by linarith only [hq']
  have hk : 0 < k q := by unfold k; linarith only [hq']
  have hcut : 1 < cutoff q θ₀ := Real.one_lt_rpow hB1 (inv_pos.mpr hq)
  have hA : 1 ≤ A := hcut.le.trans bad
  have hpow : 8*M q*C q/min 1 θ₀ ≤ A^q := by
    have h := Real.rpow_le_rpow (show 0 ≤ cutoff q θ₀ by linarith only [hcut]) bad hq.le
    rwa [cutoff,Real.rpow_inv_rpow (by linarith only [hB1]) hq.ne'] at h
  have hqa : A^q ≤ A := by simpa using Real.rpow_le_rpow_of_exponent_le hA hq1
  have hqu : A^q ≤ A^(q/k q) := by
    apply Real.rpow_le_rpow_of_exponent_le hA
    rw [le_div_iff₀ hk,k]; nlinarith only [sq_nonneg q]
  have hbig := (h8.trans hB).trans hpow
  refine ⟨⟨hq,hq',by linarith only [hbig,hqa,hM1],by linarith only [hbig,hqa,hM1,hmM],?_,?_⟩,?_,hqu⟩
  · have hp : (m q)^q ≤ m q := by simpa using Real.rpow_le_rpow_of_exponent_le hm.le hq1
    calc
      _ ≤ 8*m q := mul_le_mul (by linarith only [hq1]) hp (by positivity) (by norm_num)
      _ ≤ A^q := by linarith only [hmM,hbig]
  · have hs := Real.sqrt_pos.mpr hq
    have hqs : q ≤ Real.sqrt q := by
      nlinarith only [Real.sq_sqrt hq.le,hs,Real.sqrt_le_one.mpr hq1]
    have hcc : 4/c q ≤ C q := by unfold C; linarith
    calc
      _ = 4/c q*(1/Real.sqrt q) := by ring
      _ ≤ C q*M q := mul_le_mul hcc ((one_div_le_one_div_of_le hq hqs).trans hM.le)
        (by positivity) hC0.le
      _ ≤ 8*M q*C q := by nlinarith only [mul_pos hC0 hM0]
      _ ≤ _ := (hB.trans hpow).trans hqu
  · rw [ε,show 1/(4*C q)*min 1 θ₀*A^q = (A^q*min 1 θ₀)/(4*C q) by ring,
        le_div_iff₀ (by positivity)]
    nlinarith only [(div_le_iff₀ hd).mp hpow]

private theorem quad {B D z : ℝ} (hd : 0 < D) (hz : 0 < z) :
    (1-z)*((B*z-D)/z^2) ≤ (B-D)^2/(4*D) := by
  have hi : (B-D)^2/(4*D) - (1-z)*((B*z-D)/z^2) =
      ((B+D)*z-2*D)^2/(4*D*z^2) := by field_simp; ring
  rw [← sub_nonneg,hi]
  positivity

private theorem vertex {z : ℝ} (hA : 0 < p.A) (hq : 0 < p.q) (hz : 0 < z) :
    p.R (-z) = (p.A+z)*(p.β-(1-z)*(p.C+p.α/(p.A+z)+
      p.t^2*((p.A-1)*(1+p.q)*z-p.q*p.A)/z^2)) := by
  unfold Params.α Params.β Params.R Params.t Params.xNull
  field_simp
  ring

/-- The witness can be a double root, or any point between two opposite zeros. -/
theorem beta_bound (hq : 0 < p.q) (hq' : p.q < 1) (hA : 2 ≤ p.A)
    (ha : 0 < p.α) (ht : 0 < p.θ)
    {z : ℝ} (hz : 0 < z) (hz' : z < 1) (hw : p.R (-z) ≤ 0) :
    p.β ≤ p.θ+p.α/p.A+p.t^2*(p.A-1)/(4*p.q) := by
  have hA0 : 0 < p.A := by linarith only [hA]
  have hk : 0 < p.k := sub_pos.mpr hq'
  have hC : p.C ≤ p.θ := by unfold Params.θ; apply le_add_of_nonneg_right; positivity
  have hc : (1-z)*(p.C+p.α/(p.A+z)) ≤ p.θ+p.α/p.A := by
    calc
      _ ≤ (1-z)*(p.θ+p.α/p.A) := mul_le_mul_of_nonneg_left
        (add_le_add hC (div_le_div_of_nonneg_left ha.le hA0 (by linarith only [hz])))
        (sub_nonneg.mpr hz'.le)
      _ ≤ p.θ+p.α/p.A := by
        nlinarith only [mul_pos hz (add_pos ht (div_pos ha hA0))]
  have hsq : (p.A-1-p.q)^2 ≤ p.A*(p.A-1) := by
    nlinarith only [hA,hq,hq',mul_nonneg hq.le (show 0 ≤ p.A-1-p.q by linarith only [hA,hq'])]
  have hu := quad (B := (p.A-1)*(1+p.q)) (mul_pos hq hA0) hz
  rw [show (p.A-1)*(1+p.q)-p.q*p.A = p.A-1-p.q by ring] at hu
  have hu' : (p.A-1-p.q)^2/(4*(p.q*p.A)) ≤ (p.A-1)/(4*p.q) := by
    rw [div_le_iff₀ (by positivity),show (p.A-1)/(4*p.q)*(4*(p.q*p.A)) =
      p.A*(p.A-1) by field_simp]
    exact hsq
  have hh := mul_le_mul_of_nonneg_left (hu.trans hu') (sq_nonneg p.t)
  rw [vertex hA0 hq hz] at hw
  have h := nonpos_of_mul_nonpos_right hw (add_pos hA0 hz)
  simp only [div_eq_mul_inv] at hc hh h ⊢
  nlinarith only [h,hc,hh]

private theorem powfac {y : ℝ} (hy : 0 < y) : y^(k q) = y*y^(-q) := by
  rw [show k q = 1+(-q) by unfold k; ring,Real.rpow_add hy,Real.rpow_one]

private theorem V_lower (h : Large q A) {y : ℝ} (hy : 0 < y) :
    y^(k q) ≤ V q A y ∧ (A-1)/q*y^(-q) ≤ V q A y := by
  have hq := h.q0
  have hk : 0 < k q := by unfold k; linarith only [h.q1]
  have hA : 1 < A := by linarith only [h.A0]
  have hS := Real.rpow_pos_of_pos hy (k q)
  have hx : y^(k q) ≤ y^(k q)/k q := by
    rw [le_div_iff₀ hk]
    simpa using mul_le_mul_of_nonneg_left (show k q ≤ 1 by unfold k; linarith only [hq]) hS.le
  have hz : 0 ≤ (A-1)/q*y^(-q) := by positivity
  have hw : 0 ≤ A/(1+q)*y^(-1-q) := by positivity
  unfold V
  constructor <;> linarith only [hx,hz,hw,hS]

private theorem V_upper (h : Large q A) : V q A A ≤ M q*A^(k q) := by
  have hq := h.q0
  have hA : 1 ≤ A := by linarith only [h.A0]
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hu : (A-1)/q*A^(-q) ≤ A^(k q)/q := by
    rw [powfac hA0,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hq]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hv : A/(1+q)*A^(-1-q) ≤ A^(k q) := by
    rw [powfac hA0]
    exact mul_le_mul ((div_le_self hA0.le (by linarith only [hq])))
      (Real.rpow_le_rpow_of_exponent_le hA (by linarith)) (by positivity) hA0.le
  unfold V M
  simp only [div_eq_mul_inv] at hu hv ⊢
  nlinarith only [hu,hv]

private theorem potential (h : Large p.q p.A) {y : ℝ} (hy : 0 < y) :
    V p.q p.A y = Saddle.height p y + V p.q p.A p.A := by
  change ChamberCritical.V p y = Saddle.height p y + ChamberCritical.V p p.A
  rw [ChamberCritical.potential hy,ChamberCritical.potential (by linarith only [h.A0]),
      Saddle.height_eq p (by linarith only [h.q0])]
  ring

private theorem force (h : Large p.q p.A) {y : ℝ} (hy : 0 < y) (hne : y ≠ p.A) :
    Saddle.W p y = p.γ * V p.q p.A y - p.θ*y^(k p.q) + p.β*J p.q y +
      p.α*(y^(k p.q)/(y-p.A)) := by
  have hk : 0 < p.k := by unfold Params.k; linarith only [h.q1]
  rw [Saddle.force_regular p (by linarith only [h.A0]) hk.ne' h.q0.ne'
    (by linarith only [h.q0]) (by linarith only [h.q0]) hy hne]
  change -p.γ*Saddle.F p y - _ + _ + _ = p.γ*ChamberCritical.V p y - _ + _ + _
  rw [ChamberCritical.potential hy,neg_mul,mul_neg]
  rfl

/-- The witness terms containing the two potentially large coefficients
are absorbed into the negative terms of the interior force. -/
theorem inner_force (h : Large p.q p.A) (ha : 0 < p.α) (ht : 0 < p.θ)
    (hb : p.β ≤ p.θ+p.α/p.A+p.t^2*(p.A-1)/(4*p.q)) {y : ℝ}
    (hy : 0 < y) (hyA : y < p.A) : Saddle.W p y ≤ V p.q p.A y/4 := by
  have hq := h.q0
  have hA : 1 < p.A := by linarith only [h.A0]
  have hA0 := zero_lt_one.trans hA
  have hg : p.γ + p.t^2/4 = 1/4 := by
    unfold Params.γ Params.t
    field_simp
    ring
  have hS := Real.rpow_pos_of_pos hy (k p.q)
  have hJ : 0 < J p.q y := by unfold J; positivity
  have hj : J p.q y ≤ y^(k p.q) := div_le_self hS.le (by linarith only [hy])
  have hu : J p.q y ≤ y^(-p.q) := by
    rw [J,powfac hy,div_le_iff₀ (by positivity)]
    nlinarith only [Real.rpow_pos_of_pos hy (-p.q)]
  have hcap : (p.θ + p.α/p.A)*J p.q y ≤ p.θ*y^(k p.q)-p.α*(y^(k p.q)/(y-p.A)) := by
    calc
      _ ≤ (p.θ + p.α/p.A)*y^(k p.q) := mul_le_mul_of_nonneg_left hj (by positivity)
      _ ≤ (p.θ + p.α/(p.A-y))*y^(k p.q) := mul_le_mul_of_nonneg_right (add_le_add_right
        (div_le_div_of_nonneg_left ha.le (sub_pos.mpr hyA) (by linarith only [hy])) _) hS.le
      _ = _ := by rw [show y-p.A = -(p.A-y) by ring,div_neg]; ring
  have hh : p.t^2*(p.A-1)/(4*p.q)*J p.q y ≤ p.t^2/4*V p.q p.A y := by
    calc
      _ ≤ p.t^2*(p.A-1)/(4*p.q)*y^(-p.q) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = p.t^2/4*((p.A-1)/p.q*y^(-p.q)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (V_lower h hy).2 (by positivity)
  rw [force h hy hyA.ne]
  nlinarith only [mul_le_mul_of_nonneg_right hb hJ.le,hcap,hh,
    congrArg (fun x => x*V p.q p.A y) hg]

private theorem scales (h : Large q A)
    (hu : 2*M q ≤ ε q*min 1 θ₀*A^q) (hv : A^q ≤ A^(q/k q))
    {θ : ℝ} (ht : 0 < θ₀) (ht' : θ₀ ≤ θ) :
    V q A A ≤ ε q*min 1 θ₀*A/2 ∧ (θ+1/q)*A ≤ ε q*θ*U q A := by
  obtain ⟨hm,hmM,hM,_,_,he,_,_⟩ := constants h.q0 h.q1
  have hM1 := hm.trans hmM
  have hA : 0 < A := by linarith only [h.A0]
  have hk : 0 < k q := by unfold k; linarith only [h.q1]
  have hd : 0 < min 1 θ₀ := lt_min zero_lt_one ht
  constructor
  · apply (V_upper h).trans
    rw [k,Real.rpow_sub hA,Real.rpow_one,← mul_div_assoc,
      div_le_iff₀ (Real.rpow_pos_of_pos hA q)]
    nlinarith only [mul_le_mul_of_nonneg_right hu hA.le]
  · have hscale := hu.trans (mul_le_mul_of_nonneg_left hv (mul_pos he hd).le)
    have hfactor : 0 < ε q*A^(q/k q) := by positivity
    have hh : 2 ≤ ε q*A^(q/k q) := by
      nlinarith only [hscale,hM1,mul_le_mul_of_nonneg_left (min_le_left 1 θ₀) hfactor.le]
    have hj : 2*(1/q) ≤ ε q*θ*A^(q/k q) := by
      nlinarith only [hscale,hM,mul_le_mul_of_nonneg_left
        ((min_le_right 1 θ₀).trans ht') hfactor.le]
    have hx : θ+1/q ≤ ε q*θ*A^(q/k q) := by
      nlinarith only [hj,mul_le_mul_of_nonneg_left hh (ht.trans_le ht').le]
    rw [eqU hk hA]
    nlinarith only [mul_le_mul_of_nonneg_right hx hA.le]

private theorem alpha_lower (h : Large p.q p.A) {l n : ℝ}
    (hp : Pair p.q p.A p.α p.β p.θ l n)
    (hb : p.β ≤ p.θ+p.α/p.A+p.t^2*(p.A-1)/(4*p.q))
    (hu : (p.θ+1/p.q)*p.A ≤ ε p.q*p.θ*U p.q p.A) :
    2*ε p.q*p.θ*U p.q p.A ≤ p.α := by
  have hA : 2 ≤ p.A := by linarith only [h.A0]
  have hA0 : 0 < p.A := by linarith only [hA]
  have hq := h.q0
  have hU : 0 < U p.q p.A := Real.rpow_pos_of_pos hA0 _
  have hK := (le_div_iff₀ hU).mp (lower h hp).1
  rw [show p.θ/C p.q = 4*ε p.q*p.θ by unfold ε; ring] at hK
  have ht : 0 ≤ p.t ∧ p.t ≤ 1 := by
    unfold Params.t
    exact ⟨by positivity,inv_le_one_of_one_le₀ (by linarith only [hq])⟩
  have hx : p.t^2*(p.A-1)/(4*p.q) ≤ (1/p.q)*p.A := by
    have hsq : p.t^2 ≤ 1 := by nlinarith only [ht.1,ht.2]
    rw [div_le_iff₀ (by positivity),show 1/p.q*p.A*(4*p.q)=4*p.A by field_simp]
    nlinarith only [hA,mul_le_mul_of_nonneg_right hsq (show 0 ≤ p.A-1 by linarith only [hA])]
  have ha := div_le_div_of_nonneg_left hp.a0.le (show (0:ℝ) < 2 by norm_num) hA
  have hy := mul_le_mul_of_nonneg_left hA hp.t0.le
  nlinarith only [hb,hK,hu,hx,ha,hy,hp.t0]

private theorem small_ordinate (h : Large q A) {y : ℝ} (hy : 0 < y)
    (hv : V q A y ≤ ε q*A) : y ≤ ε q*U q A := by
  obtain ⟨_,_,_,_,_,he,he1,_⟩ := constants h.q0 h.q1
  have hA : 0 < A := by linarith only [h.A0]
  have hk : 0 < k q := by unfold k; linarith only [h.q1]
  have hU : 0 < U q A := Real.rpow_pos_of_pos hA _
  have hw : ε q ≤ (ε q)^(k q) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge he he1.le
      (show k q ≤ 1 by unfold k; linarith only [h.q0])
  have hh : y^(k q) ≤ (ε q*U q A)^(k q) := by
    rw [Real.mul_rpow he.le hU.le,powU hk hA]
    exact ((V_lower h hy).1.trans hv).trans (mul_le_mul_of_nonneg_right hw hA.le)
  by_contra! bad
  exact (Real.rpow_lt_rpow (mul_pos he hU).le bad hk).not_ge hh

theorem outer_force (h : Large p.q p.A) (ht : 0 < p.θ) (hb : 0 < p.β)
    (ha : 2*ε p.q*p.θ*U p.q p.A ≤ p.α)
    {y : ℝ} (hyA : p.A < y) (hyU : y ≤ ε p.q*U p.q p.A) :
    ε p.q*p.θ*p.A ≤ Saddle.W p y := by
  obtain ⟨_,_,_,_,_,he,he1,_⟩ := constants h.q0 h.q1
  have hA : 0 < p.A := by linarith only [h.A0]
  have hq := h.q0
  have hk : 0 < k p.q := by unfold k; linarith only [h.q1]
  have hU : 0 < U p.q p.A := Real.rpow_pos_of_pos hA _
  have hy := hA.trans hyA
  have hn := Real.rpow_pos_of_pos hy (-p.q)
  have ha' : 0 < p.α := (show 0 < 2*ε p.q*p.θ*U p.q p.A by positivity).trans_le ha
  have hp : y^(-p.q) ≤ y^(k p.q)/(y-p.A) := by
    rw [le_div_iff₀ (sub_pos.mpr hyA),powfac hy]
    nlinarith only [mul_pos hA hn]
  have ht' : p.θ*y ≤ p.α/2 := by
    nlinarith only [ha,mul_le_mul_of_nonneg_left hyU ht.le]
  have ht'' : p.θ*y^(k p.q) ≤ p.α/2*y^(-p.q) := by
    rw [powfac hy,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ht' hn.le
  have hγ : 0 ≤ p.γ := by unfold Params.γ; positivity
  have hV := (Real.rpow_pos_of_pos hy (k p.q)).trans_le (V_lower h hy).1
  have hJ : 0 < J p.q y := by unfold J; positivity
  have hy' : y ≤ U p.q p.A := by
    nlinarith only [hyU,mul_le_mul_of_nonneg_right he1.le hU.le]
  calc
    _ = ε p.q*p.θ*U p.q p.A*(U p.q p.A)^(-p.q) := by
      rw [mul_assoc (ε p.q*p.θ),← powfac hU,powU hk hA]
    _ ≤ p.α/2*y^(-p.q) := mul_le_mul (by linarith only [ha])
      (Real.rpow_le_rpow_of_nonpos hy hy' (neg_nonpos.mpr hq.le)) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [force h hy hyA.ne']
      nlinarith only [mul_nonneg hγ hV.le,mul_pos hb hJ,ht'',
        mul_le_mul_of_nonneg_left hp ha'.le]

private theorem flight_pair (h : Large p.q p.A)
    (ht : 0 < p.θ) (ha : 0 < p.α) (hb : 0 < p.β)
    (s : Saddle.Flights p) (hs : s.e.duration ≤ s.i.duration) :
    ∃ x ∈ Ioc 0 s.e.h, Pair p.q p.A p.α p.β p.θ (s.l x) (s.n x) := by
  have hA : 0 < p.A := by linarith only [h.A0]
  have hm : m p.q < p.A := by linarith only [h.Am,hA]
  obtain ⟨x,hx,hw,_,hlm⟩ := ChamberCritical.critical_crossing h.q0
    (by linarith only [h.q1]) hm ht ha hb s hs
  have hx' : x ∈ Ioc 0 s.e.h := ⟨hx.1,hx.2.trans (min_le_left _ _)⟩
  obtain ⟨hl,hlA,hlh⟩ := s.left x ⟨hx.1,hx.2.trans (min_le_right _ _)⟩
  obtain ⟨hAn,hnh⟩ := s.right x hx'
  have hn := hA.trans hAn
  have he : V p.q p.A (s.l x) = V p.q p.A (s.n x) := by
    rw [potential h hl,potential h hn,hlh,hnh]
  refine ⟨x,hx',ha,hb,ht,hl,hlm,hAn,he,?_⟩
  rw [force h hn hAn.ne',force h hl hlA.ne,he] at hw
  rw [show p.A - s.l x = -(s.l x - p.A) by ring,div_neg]
  linarith only [hw]

theorem matched_bound (hq : 0 < p.q) (hq' : p.q < 1/3)
    (ha : 0 < p.α) (hb : 0 < p.β) (ht₀ : 0 < θ₀) (htt : θ₀ ≤ p.θ)
    {z : ℝ} (hz : 0 < z) (hz' : z < 1) (hw : p.R (-z) ≤ 0)
    (s : Saddle.Flights p) (hs : s.e.duration ≤ s.i.duration) :
    p.A < cutoff p.q θ₀ := by
  by_contra! bad
  obtain ⟨h,hu,hv⟩ := thresholds hq hq' ht₀ bad
  have hA : 0 < p.A := by linarith only [h.A0]
  have ht := ht₀.trans_le htt
  have hU : 0 < U p.q p.A := Real.rpow_pos_of_pos hA _
  obtain ⟨_,_,_,_,_,he,_,hec⟩ := constants hq hq'
  obtain ⟨hV,hscale⟩ := scales h hu hv ht₀ htt
  have hβ := beta_bound hq (by linarith only [hq']) (by linarith only [h.A0])
    ha ht hz hz' hw
  obtain ⟨x,hx,hpair⟩ := flight_pair h ht ha hb s hs
  have hα := alpha_lower h hpair hβ hscale
  have hn : ε p.q*U p.q p.A < s.n x :=
    (mul_lt_mul_of_pos_right hec hU).trans_le (far h hpair).2.1
  let δ := ε p.q*min 1 θ₀*p.A/2
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ₁ : 2*δ ≤ ε p.q*p.A := by
    unfold δ
    nlinarith only [mul_le_mul_of_nonneg_left (min_le_left 1 θ₀) (mul_pos he hA).le]
  have hδt : 2*δ ≤ ε p.q*p.θ*p.A := by
    unfold δ
    nlinarith only [mul_le_mul_of_nonneg_left ((min_le_right 1 θ₀).trans htt)
      (mul_pos he hA).le]
  change V p.q p.A p.A ≤ δ at hV
  have hshort (u : ℝ) (hu : u ∈ Ioc 0 s.e.h) (hsmall : u ≤ δ) :
      s.n u ≤ ε p.q*U p.q p.A := by
    obtain ⟨hy,hheight⟩ := s.right u hu
    apply small_ordinate h (hA.trans hy)
    rw [potential h (hA.trans hy),hheight]
    linarith only [hsmall,hV,hδ₁]
  have hturn : δ ≤ s.e.h := by
    by_contra! ht'
    exact hn.not_ge (hshort x hx (hx.2.trans ht'.le))
  have hout : δ ≤ s.e.n.speed 0 := by
    apply outer_speed s.e hδ hturn
    intro u hu
    have hu' : u ∈ Ioc 0 s.e.h := ⟨hu.1,hu.2.le.trans hturn⟩
    exact hδt.trans (outer_force h ht hb hα (s.right u hu').1 (hshort u hu' hu.2.le))
  have hin : s.i.n.speed 0 ≤ V p.q p.A p.A/2 := by
    apply inner_speed s.i ((Real.rpow_pos_of_pos hA _).le.trans (V_lower h hA).1)
    intro u hu
    obtain ⟨hy,hyA,hh⟩ := s.left u ⟨hu.1,hu.2.le⟩
    change Saddle.W p (s.l u) ≤ _
    have he' := inner_force h ha ht hβ hy hyA
    rwa [potential h hy,hh] at he'
  linarith only [s.common.2,hout,hin,hV,hδ]

open FourCycles.Saddle in
/-- The cutoff uses a single physical return of multiplier at most one.
There is no sign restriction on C, simplicity condition on the opposite
zeros, or upper bound on the residues. -/
theorem physical (hq : 0 < p.q) (hq' : p.q < 1/3) (hA : 0 < p.A)
    (ha : 0 < p.α) (hb : 0 < p.β) (ht₀ : 0 < θ₀) (htt : θ₀ ≤ p.θ)
    {z : ℝ} (hz : 0 < z) (hz' : z < 1) (hw : p.R (-z) ≤ 0)
    {Γ : Orbit} (hu : Γ ⊆ upperHalfPlane) {P : ℝ → ℝ} {r : ℝ}
    (hP : ReturnAt p.field Γ P r) (hn : deriv P r ≤ 1) :
    p.A < cutoff p.q θ₀ := by
  have hp := p.saddleRange_of_positive hA hq (by linarith only [hq'])
  obtain ⟨L,hL,d,he⟩ := flights_of_return hp hu hP
  rw [he,←Real.exp_zero,Real.exp_le_exp,sub_nonpos] at hn
  exact matched_bound hq hq' ha hb ht₀ htt hz hz' hw (d.paired hp) hn

end
end ChamberSplitBound
