/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Local copy of ChamberLoopMass.lean from the manuscript archive.
   Only imports have been renamed. -/
import StrandRefAscentRows261

/-!
Positivity of the unnormalized homoclinic mass. The smooth
pressure test has strictly positive secants with every
ordinate above the damping section. Applied at the sign
switch, this gives positive mass. At a weak focus the
quotient of the pressure test by y gives positive first
moment as well. No opposite-root hypothesis enters.
-/
namespace ChamberLoopMass
noncomputable section
open Set Filter MeasureTheory FourCycles
open ChamberPressure ChamberLoopBarrier ChamberAscent
open scoped Topology
variable {p : Params} {q A α β θ x y n : ℝ}

def ψ (q A α β θ y : ℝ) :=
  b₁ q A α β θ*y+c₁ q A α β θ - β*dminus q A*delta q y

structure Range (q A α β θ : ℝ) : Prop where
  q0 : 0 < q
  q1 : q < 1/3
  large : 2 ≤ A
  alpha : 0 ≤ α
  theta : 0 < θ
  beta : θ < β
  ratio : β*fval q A ≤ θ

theorem of_admissible (hp : p.admissible) : Range p.q p.A p.α p.β p.θ := by
  have h₀ := hp.1
  have hq := hp.2.1.1
  have hk : 0 < 1-p.q := by linarith only [hp.2.1.2.1]
  have hb := hp.2.1.2.2.2.trans hp.2.2.2.1
  refine ⟨hq,hp.2.1.2.1,(p.A_gt hp).le,hp.2.2.1.le,hp.2.1.2.2.2,hp.2.2.2.1,?_⟩
  have he : fval p.q p.A = p.f p.p := by
    unfold fval Params.f Params.p Params.k
    field_simp; ring
  rw [he,mul_comm]
  exact ((lt_div_iff₀ hb).mp hp.2.2.2.2.2).le

private def num (q x y : ℝ) := (1+2*q)*(1+x)*(1+y)-(2+x+y)
private def den (x y : ℝ) := (1+x)^2*(1+y)^2
private def rate (q A α β θ x y : ℝ) :=
  b₁ q A α β θ + β*dminus q A*num q x y/den x y

private theorem difference (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ψ q A α β θ x-ψ q A α β θ y=(x-y)*rate q A α β θ x y := by
  unfold ψ rate delta num den
  field_simp; ring

namespace Range
variable (h : Range q A α β θ)
include h

private theorem constants : 0 < dA q A ∧ 0 < β*dminus q A ∧ 0 < b₁ q A α β θ := by
  have hq := h.q0
  have hk : 0 < 1-q := by linarith only [h.q1]
  have hA : 0 < A-1 := by linarith only [h.large]
  have hb := h.theta.trans h.beta
  have ht := h.theta
  have ha := h.alpha
  refine ⟨?_,mul_pos hb ?_,by unfold b₁; positivity⟩
  · unfold dA
    field_simp
    linarith only [hq,mul_pos hA (show 0 < 1+q by positivity)]
  unfold dminus
  field_simp
  linarith only [h.q1,mul_le_mul_of_nonneg_right h.large hk.le]

private theorem center : 0 ≤ ψ q A α β θ A ∧ ψ q A α β θ 0 < ψ q A α β θ A := by
  have hq := h.q0
  have hk : 0 < 1-q := by linarith only [h.q1]
  have hA : 0 < A := by linarith only [h.large]
  have hA' : 0 < A-1 := by linarith only [h.large]
  have hh := h.alpha
  have hgap := sub_nonneg.mpr h.ratio
  have h₀ : ψ q A α β θ 0 = 2*(α+A*(θ-β))/(1+q) := by
    unfold ψ b₁ c₁ delta dminus
    field_simp; ring
  have h₁ : ψ q A α β θ A = (A*(A-1)/q+2*A/(1+q))*(θ-β*fval q A)+
      α*(A/(1-q)+2/(1+q)) := by
    unfold ψ b₁ c₁ delta dminus fval
    field_simp; ring
  have bound : 2*α/(1+q) ≤ ψ q A α β θ A := by
    rw [h₁]
    have htop : 0 ≤ (A*(A-1)/q+2*A/(1+q))*(θ-β*fval q A) := by positivity
    have hlow : 0 ≤ α*(A/(1-q)) := by positivity
    simp only [div_eq_mul_inv] at htop hlow ⊢
    linarith only [htop,hlow]
  refine ⟨le_trans (by positivity) bound,lt_of_lt_of_le ?_ bound⟩
  rw [h₀,div_lt_div_iff_of_pos_right (by positivity)]
  linarith only [mul_neg_of_pos_of_neg hA (sub_neg.mpr h.beta)]

private theorem rate_pos (hx : A ≤ x) (hy : 0 ≤ y) : 0 < rate q A α β θ x y := by
  obtain ⟨_,hb,hc⟩ := h.constants
  have hA : 0 < A := by linarith only [h.large]
  have hx₀ := hA.trans_le hx
  have hq := h.q0
  have hd : 0 < den x y := by unfold den; positivity
  have hd' : 0 < den A 0 := by unfold den; positivity
  have hsec : 0 < rate q A α β θ A 0 := by
    have ht := sub_pos.mpr h.center.2
    rw [difference hA.le le_rfl,sub_zero] at ht
    exact pos_of_mul_pos_right ht hA.le
  have hnum : num q A 0 ≤ num q x y := by
    unfold num
    linarith only [mul_nonneg hq.le (sub_nonneg.mpr hx),
      mul_nonneg (show 0 ≤ x+2*q*(1+x) by positivity) hy]
  have hden : den A 0 ≤ den x y := by unfold den; gcongr
  unfold rate at hsec ⊢
  field_simp at hsec ⊢
  linarith only [hsec,mul_le_mul_of_nonneg_left hnum hb.le,
    mul_le_mul_of_nonneg_left hden hc.le]

/-- The switch may be anywhere above A. -/
theorem order (hn : A < n) (hy : 0 < y) :
    0 < ψ q A α β θ n ∧
    (y < n → ψ q A α β θ y < ψ q A α β θ n) ∧
    (n < y → ψ q A α β θ n < ψ q A α β θ y) := by
  have hA : 0 < A := by linarith only [h.large]
  have hl (y : ℝ) (hy : 0 < y) (hyn : y < n) : ψ q A α β θ y < ψ q A α β θ n := by
    rw [←sub_pos,difference (hA.trans hn).le hy.le]
    exact mul_pos (sub_pos.mpr hyn) (h.rate_pos hn.le hy.le)
  refine ⟨h.center.1.trans_lt (hl _ hA hn),hl _ hy,?_⟩
  intro hny
  rw [←sub_pos,difference hy.le (hA.trans hn).le]
  exact mul_pos (sub_pos.mpr hny) (h.rate_pos (hn.trans hny).le (hA.trans hn).le)

end Range

private theorem ratio_mono (hq : 0 < q) (hk : q < 1) (hβ : 0 < β)
    (hd : 0 ≤ dminus q A) (hb : A*θ ≤ β) :
    StrictMonoOn (fun y => ψ q A 0 β θ y / y) (Ioi 0) := by
  have hc : c₁ q A 0 β θ < 0 := by
    have hh := sub_pos.mpr hk
    unfold c₁; field_simp
    linarith only [mul_le_mul_of_nonneg_right hb hh.le,mul_pos hβ hq]
  have he (u : ℝ) (hu : 0 < u) : ψ q A 0 β θ u/u =
      b₁ q A 0 β θ-(-c₁ q A 0 β θ)/u -
        β*dminus q A*(2*q/(u*(1+u))+1/(1+u)^2) := by
    unfold ψ delta; field_simp; ring
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  change ψ q A 0 β θ x/x < ψ q A 0 β θ y/y
  rw [he _ hx,he _ hy]
  have ht : -c₁ q A 0 β θ/y < -c₁ q A 0 β θ/x := by gcongr; exact neg_pos.mpr hc
  have hu : 2*q/(y*(1+y))+1/(1+y)^2 ≤ 2*q/(x*(1+x))+1/(1+x)^2 := by gcongr
  linarith only [ht,mul_le_mul_of_nonneg_left hu (mul_nonneg hβ.le hd)]

variable {f g : Branch} {l u b M m d S : ℝ} {w : ℝ → ℝ}

private theorem inner (h : ChamberAscentRows.Pair p f g l u b)
    (hy : y ∈ Ioc l p.A) : 0 < E f g y := by
  have hi := h.ordering.1
  obtain ⟨t,ht,ht'⟩ := exists_between hy.1
  apply lt_of_le_of_lt _ (hi ⟨ht,ht'.le.trans hy.2⟩ hy ht')
  have : (𝓝[Ioo l u] l).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT (h.sectionL.trans h.sectionU)]; infer_instance
  apply le_of_tendsto h.start_E
  filter_upwards [eventually_mem_nhdsWithin,(eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds]
    with s hs hst
  exact hi.monotoneOn ⟨hs.1,(hst.trans ht').le.trans hy.2⟩ ⟨ht,ht'.le.trans hy.2⟩ hst.le

structure Switch (w : ℝ → ℝ) (n : ℝ) : Prop where
  hi : ∀ y ∈ Ioc 0 n, 0 ≤ w y
  ho : ∀ y ∈ Ioi n, w y ≤ 0
  interval : ∃ a b, 0 ≤ a ∧ a < b ∧ b ≤ n ∧ ∀ y ∈ Ioo a b, 0 < w y


/-- The end point is used as a switch if there is no negative tail. -/
theorem switch (h : ChamberAscentRows.Pair p f g l u b) :
    ∃ n ∈ Ioc p.A u, E f g n=0 ∧ Switch (E f g) n := by
  have hs (n : ℝ) (hn : p.A < n) :
      ∃ a b, 0 ≤ a ∧ a < b ∧ b ≤ n ∧ ∀ y ∈ Ioo a b, 0 < E f g y :=
    ⟨l,p.A,h.lo.le,h.sectionL,hn.le,fun _ hy => inner h ⟨hy.1,hy.2.le⟩⟩
  by_cases hn : ∃ x ∈ Ioo p.A u, E f g x<0
  · obtain ⟨x,hx,h₀⟩ := hn
    have hc : ContinuousOn (E f g) (Icc p.A x) := by
      intro t ht
      have hh : t ∈ Ioo l u := ⟨h.sectionL.trans_le ht.1,ht.2.trans_lt hx.2⟩
      exact (((h.rise.motion _ hh).adjoint.fun_sub (h.fall.motion _ hh).adjoint).continuousAt).continuousWithinAt
    obtain ⟨n,h₁,h₂⟩ := intermediate_value_Ioo' hx.1.le hc ⟨h₀,inner h ⟨h.sectionL,le_rfl⟩⟩
    have ha : n ∈ Ico p.A u := ⟨h₁.1.le,h₁.2.trans hx.2⟩
    refine ⟨n,⟨h₁.1,ha.2.le⟩,h₂,?_,?_,hs n h₁.1⟩
    · intro y hy
      by_cases hb : y ∈ Ioo l u
      · rcases le_total y p.A with hg|hg
        · exact (inner h ⟨hb.1,hg⟩).le
        exact h₂ ▸ h.ordering.2.antitoneOn ⟨hg,hb.2⟩ ha hy.2
      exact (h.outside hb).ge
    intro y hy
    by_cases hb : y ∈ Ioo l u
    · exact h₂ ▸ h.ordering.2.antitoneOn ha ⟨ha.1.trans hy.le,hb.2⟩ hy.le
    exact (h.outside hb).le
  push Not at hn
  refine ⟨u,⟨h.sectionU,le_rfl⟩,h.outside (by simp),?_,?_,hs u h.sectionU⟩
  · intro y hy
    by_cases hb : y ∈ Ioo l u
    · rcases le_or_gt y p.A with hg|hg
      · exact (inner h ⟨hb.1,hg⟩).le
      exact hn _ ⟨hg,hb.2⟩
    exact (h.outside hb).ge
  exact fun _ hy => (h.outside (fun hx => hx.2.asymm hy)).le



private theorem linear {g j h : ℝ → ℝ} {u v : ℝ}
    (U : Reads g u) (V : Reads j v) (a b : ℝ)
    (he : ∀ y, a*g y+b*j y=h y) : Reads h (a*u+b*v) := by
  rw [←funext he]
  have ha := U.1.const_mul a
  have hb := V.1.const_mul b
  refine ⟨ha.add hb,?_⟩
  rw [integral_add ha hb,integral_const_mul,integral_const_mul,U.2,V.2]

private theorem reads (W : Row q A w M m d S) (H : Identity q A α β θ M m d S) :
    Reads (fun y => ChamberLoopBarrier.mass q w y*ψ q A α β θ y) (α*dA q A*S) := by
  let b := b₁ q A α β θ
  let c := c₁ q A α β θ
  have U : Reads (fun y => ChamberLoopBarrier.mass q w y*(b*y+c)) (b*m+c*M) := by
    apply linear W.ave W.nrm b c
    intro y; unfold first; ring
  unfold Identity at H
  rw [show α*dA q A*S=1*(b*m+c*M)+(-β*dminus q A)*d by unfold b c; linarith only [H]]
  apply linear U W.smooth
  intro y; unfold ψ b c ChamberLoopBarrier.moment; ring

private theorem Switch.upper (ht : Switch w n) {p t : ℝ → ℝ}
    (P : Reads (fun y => ChamberLoopBarrier.mass q w y*p y) d)
    (T : Reads (fun y => ChamberLoopBarrier.mass q w y*t y) S)
    (he : p n=t n) (hi : ∀ y, 0 < y → y < n → p y<t y)
    (ho : ∀ y, 0 < y → n < y → t y<p y) : d < S := by
  obtain ⟨a,b,h₀,ha,hb,h₁⟩ := ht.interval
  have H : Reads (fun y => r q y*w y*(t y-p y)) (S-d) := by
    rw [show S-d=1*S+(-1)*d by ring]
    apply linear T P
    intro y; unfold ChamberLoopBarrier.mass; ring
  rw [←sub_pos,←H.2]
  refine pos_integral H.1 ?_ h₀ ha ?_
  · intro y hy
    rcases lt_trichotomy y n with hl|hl|hl
    · exact mul_nonneg (mul_nonneg (rpos hy).le (ht.hi _ ⟨hy,hl.le⟩))
        (sub_nonneg.mpr (hi y hy hl).le)
    · simp [hl,he]
    exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (rpos hy).le (ht.ho _ hl))
      (sub_nonpos.mpr (ho y hy hl).le)
  intro y hy
  have hf := h₀.trans_lt hy.1
  exact mul_pos (mul_pos (rpos hf) (h₁ _ hy)) (sub_pos.mpr (hi _ hf (hy.2.trans_le hb)))

private theorem mass_pos (W : Row q A w M m d S) (H : Identity q A α β θ M m d S)
    (ht : Switch w n) (hS : 0 ≤ α*dA q A*S)
    (hn : 0 < ψ q A α β θ n)
    (hi : ∀ y, 0 < y → y < n → ψ q A α β θ y < ψ q A α β θ n)
    (ho : ∀ y, 0 < y → n < y → ψ q A α β θ n < ψ q A α β θ y) : 0 < M := by
  let c := ψ q A α β θ n
  have V : Reads (fun y => ChamberLoopBarrier.mass q w y*c) (c*M) := by
    rw [show c*M=c*M+0*M by ring]
    apply linear W.nrm W.nrm; intro y; ring
  have h := ht.upper (t:=fun _ => c) (reads W H) V rfl hi ho
  exact pos_of_mul_pos_right (hS.trans_lt h) hn.le

private theorem mean_pos (W : Row q A w M m d S) (H : Identity q A α β θ M m d S)
    (ht : Switch w n) (hS : 0 ≤ α*dA q A*S) (hn : 0 < n)
    (hc : 0 < ψ q A α β θ n)
    (hi : StrictMonoOn (fun y => ψ q A α β θ y/y) (Ioi 0)) : 0 < m := by
  let c := ψ q A α β θ n/n
  have V : Reads (fun y => ChamberLoopBarrier.mass q w y*(c*y)) (c*m) := by
    rw [show c*m=c*m+0*m by ring]
    apply linear W.ave W.ave; intro y; unfold first; ring
  have h := ht.upper (t:=fun y => c*y) (reads W H) V (div_mul_cancel₀ _ hn.ne').symm
    (fun y hy hyn => (div_lt_iff₀ hy).mp (hi hy hn hyn))
    (fun y hy hny => (lt_div_iff₀ hy).mp (hi hn hy hny))
  exact pos_of_mul_pos_right (hS.trans_lt h) (div_pos hc hn).le



theorem pressure_positive (hp : Range p.q p.A p.α p.β p.θ)
    (h : ChamberAscentRows.Pair p f g l u b) (W : Row p.q p.A (E f g) M m d S) :
    0 < M ∧ (p.α=0 → p.A*p.θ ≤ p.β → 0 < m) := by
  have hq : p.q < 1/2 := by linarith only [hp.q1]
  have H : ChamberCollision.Basic p := ⟨h.lo.trans h.sectionL,hp.q0,by linarith only [hp.q1]⟩
  have hI := h.identity H hq W
  obtain ⟨ha,hb,_⟩ := hp.constants
  have hS : 0 ≤ p.α*dA p.q p.A*S :=
    mul_nonneg (mul_nonneg hp.alpha ha.le) (h.pole_nonneg hp.q0 hq W)
  obtain ⟨n,hn,_,ht⟩ := switch h
  have hn' := H.apos.trans hn.1
  have hc := (hp.order hn.1 hn').1
  refine ⟨mass_pos W hI ht hS hc (fun _ hy => (hp.order hn.1 hy).2.1)
    (fun _ hy => (hp.order hn.1 hy).2.2),?_⟩
  intro h₀ hβ
  refine mean_pos W hI ht hS hn' hc ?_
  rw [h₀]
  exact ratio_mono H.qpos H.qhi (hp.theta.trans hp.beta)
    (pos_of_mul_pos_right hb (hp.theta.trans hp.beta).le).le hβ

theorem strong (hp : p.admissible)
    (h : ChamberAscentRows.Pair p f g l u b) (W : Row p.q p.A (E f g) M m d S) :
    0 < M := (pressure_positive (of_admissible hp) h W).1

#print axioms pressure_positive
#print axioms strong



/-! Outside the nonrepelling range the test at A can have either
sign. In that case the integral on the full right sheet replaces
its point value. Its strict sign uses the actual saddle, convexity
of the nullcline and a bound on β. -/

private def D (p : Params) := 2*p.α/(1+p.q)
private def η (p : Params) (y : ℝ) := ψ p.q p.A p.α p.β p.θ y-D p
private def d₁ (p : Params) := 1/(1-p.q)
private def d₂ (p : Params) := (p.A-1)/p.q
private def d₃ (p : Params) := p.A/(1+p.q)

/-- Conditions of the two splitting-derivative tests. -/
structure General (p : Params) : Prop where
  q0 : 0 < p.q
  q1 : p.q < 1/3
  large : 1 < p.A
  C : 0 < p.C
  alpha : 0 ≤ p.α
  beta₁ : 3*p.θ < p.β
  beta₂ : (1+p.A)*p.θ < p.β

namespace General
variable (h : General p)
include h

private theorem basic : ChamberCollision.Basic p :=
  ⟨zero_lt_one.trans h.large,h.q0,by linarith only [h.q1]⟩

private theorem theta : 0 < p.θ := by
  have hh := h.C
  have hq := h.q0
  have hk := sub_pos.mpr h.basic.qhi
  unfold Params.θ Params.k
  positivity

private theorem Dnonneg : 0 ≤ D p := by
  have ha := h.alpha
  have hq := h.q0
  unfold D
  positivity

private theorem dpos (hy : 0 < y) : 0 < ChamberCollision.d p.q p.A y := by
  have hq := h.q0
  have hk := sub_pos.mpr h.basic.qhi
  have hA := sub_pos.mpr h.large
  have hA' := h.basic.apos
  unfold ChamberCollision.d
  positivity

omit h in
private theorem cont (hy : 0 < y) : ContinuousAt (η p) y := by
  have hz : 1+y ≠ 0 := by positivity
  unfold η ψ delta
  fun_prop (disch := positivity)

private theorem slope (hy : 0 < y) :
    HasDerivAt (fun y => η p y/y)
    (2*((p.β*d₁ p-p.θ*d₃ p)*y^3+(p.β*(d₂ p+d₃ p)-3*p.θ*d₃ p)*y^2+
        (p.β-p.θ)*d₃ p*(3*y+1))/(y^2*(1+y)^3)) y := by
  have hz : 1+y ≠ 0 := by positivity
  have hq := h.q0
  have hk := sub_pos.mpr h.basic.qhi
  have L := hasDerivAt_id' y
  have I := L.const_add 1
  have J := ((hasDerivAt_const y (1+2*p.q)).fun_div I hz).fun_sub
    ((hasDerivAt_const y (1:ℝ)).fun_div (I.fun_pow 2) (pow_ne_zero _ hz))
  have K := ((L.const_mul (b₁ p.q p.A p.α p.β p.θ)).add_const
    (c₁ p.q p.A p.α p.β p.θ)).fun_sub (J.const_mul (p.β*dminus p.q p.A))
  refine (((K.sub_const (D p)).fun_div L hy.ne')).congr_deriv ?_
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  unfold b₁ c₁ D dminus d₁ d₂ d₃
  field_simp
  ring

private theorem mono : StrictMonoOn (fun y => η p y/y) (Ioi 0) := by
  have hq := h.q0
  have hk := sub_pos.mpr h.basic.qhi
  have hA := sub_pos.mpr h.large
  have hA' := h.basic.apos
  have ht := h.theta
  have hb : 0 < p.β := by linarith only [ht,h.beta₁]
  have h₂ : 0 < d₂ p := by unfold d₂; positivity
  have h₃ : 0 < d₃ p := by unfold d₃; positivity
  have hC : 0 < p.β-p.θ := by linarith only [ht,h.beta₁]
  have hB : 0 < p.β*(d₂ p+d₃ p)-3*p.θ*d₃ p := by
    linarith only [mul_pos hb h₂,mul_lt_mul_of_pos_right h.beta₁ h₃]
  have hD : 0 < p.β*d₁ p-p.θ*d₃ p := by
    unfold d₁ d₃
    field_simp
    linarith only [h.beta₂,ht,mul_pos hq hb,mul_pos ht (mul_pos hA' hq)]
  apply strictMonoOn_of_deriv_pos (convex_Ioi _) (fun _ hy => (h.slope hy).continuousAt.continuousWithinAt)
  rw [interior_Ioi]
  intro y hy
  change 0 < y at hy
  rw [(h.slope hy).deriv]
  positivity

private theorem endpoints (hu : p.A < u) (hr : p.R u=0) :
    ChamberCollision.U p p.A<0 ∧ 0 ≤ ChamberCollision.U p u := by
  have hA := h.basic.apos
  have hq := h.q0
  have hk := sub_pos.mpr h.basic.qhi
  have hu' := hA.trans hu
  have hD := h.dpos hA
  have hγ : 0 < p.γ := by unfold Params.γ Params.t; positivity
  have hs : 0 ≤ ChamberCollision.scale p := mul_nonneg h.alpha hD.le
  have hl : ChamberCollision.L₀ p p.A < 0 := by
    unfold ChamberCollision.L₀
    have hh := (lt_div_iff₀ (show 0 < 1+p.A by positivity)).mpr
      (show p.θ*p.A*(1+p.A)<p.β*p.A by linarith only [mul_lt_mul_of_pos_right h.beta₂ hA])
    linarith only [hh,mul_pos hγ hD]
  have ha : 0 < p.A^2/p.k-p.A/(1+p.q) := by
    unfold Params.k
    field_simp
    have hh : 0 < p.A*(1+p.q)-(1-p.q) := by
      linarith only [h.large,hq,mul_pos hq hA]
    linarith only [mul_pos hA hh]
  refine ⟨?_,?_⟩
  · unfold ChamberCollision.U
    linarith only [mul_neg_of_pos_of_neg (mul_pos hA hD) hl,mul_nonneg h.alpha ha.le]
  have hh : 0 < p.h u := by unfold Params.h; positivity
  have he := ChamberCollision.DU₀ h.basic hu'
  rw [hr,mul_zero,zero_sub] at he
  apply nonneg_of_mul_nonneg_right _ hh
  linarith only [he,mul_nonneg (mul_nonneg hs hu'.le) (show 0 ≤ 1+u by positivity)]


private theorem chord (hu : p.A < u) (hr : p.R u=0) (hy : y ∈ Ioo p.A u) :
    p.R y < -(1+p.A)*p.α*(u-y)/(u-p.A) := by
  have hA := h.basic.apos
  have hA' := sub_pos.mpr h.large
  have hq := h.q0
  have hc := h.C
  have ht : 0 < p.t := by unfold Params.t; positivity
  have hy' := hA.trans hy.1
  have hu' := hA.trans hu
  have hu₁ := sub_pos.mpr hu
  have hy₁ := sub_pos.mpr hy.1
  have hy₂ := sub_pos.mpr hy.2
  have he : (u-y)*p.R p.A+(y-p.A)*p.R u-(u-p.A)*p.R y =
      (u-y)*(y-p.A)*(u-p.A)*(p.C+(p.A-1)*p.t/(y*u)+
        p.q*p.t^2*(p.A*u+p.A*y+y*u)/(y*u)^2) := by
    rw [p.R_expand hA.ne',p.R_expand hu'.ne',p.R_expand hy'.ne']
    field_simp; ring
  have hg : 0 < (u-y)*p.R p.A+(y-p.A)*p.R u-(u-p.A)*p.R y := by rw [he]; positivity
  have hh : -(1+p.A)*p.α=p.R p.A := by unfold Params.α; field_simp
  rw [hh,lt_div_iff₀ hu₁]
  rw [hr] at hg
  linarith only [hg]

private def weighted (p : Params) (y : ℝ) := r p.q y*η p y

omit h in
private theorem weighted_cont (hy : 0 < y) : ContinuousAt (weighted p) y :=
  (dr hy).continuousAt.mul (cont hy)

/-- The primitive correction vanishes at both ends and differentiates
to the signed linear chord. Since r decreases, differentiating r in
that correction improves the bound. -/
private theorem right (hu : p.A < u) (hr : p.R u=0) :
    0 < ∫ y in Ioo p.A u, weighted p y := by
  have hA := h.basic.apos
  let c := (1+p.A)*p.α/(u-p.A)
  have hc : 0 ≤ c := by have := h.alpha; unfold c; positivity
  let F (y : ℝ) := r p.q y*(ChamberCollision.U p y + c*(y-p.A)*(u-y))
  let T (y : ℝ) := ∫ t in p.A..y, weighted p t
  have hw : ContinuousOn (weighted p) (Icc p.A u) :=
    fun y hy => (weighted_cont (hA.trans_le hy.1)).continuousWithinAt
  have hv := hw.mono Ioo_subset_Icc_self
  have hi : IntervalIntegrable (weighted p) volume p.A u := hw.intervalIntegrable_of_Icc hu.le
  have hT : ContinuousOn T (Icc p.A u) := by
    rw [←uIcc_of_le hu.le]
    exact intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  let G (y : ℝ) := r p.q y*(ChamberCollision.amount p y+2*p.R y+c*(u+p.A-2*y)
      -(1+2*p.q)/y*c*(y-p.A)*(u-y))
  have hd (y : ℝ) (hy : 0 < y) : HasDerivAt F (G y) y := by
    have L := hasDerivAt_id' y
    have H := ((L.sub_const p.A).const_mul c).fun_mul (L.const_sub u)
    refine ((dr hy).fun_mul ((ChamberCollision.DU h.basic hy).fun_add H)).congr_deriv ?_
    unfold G ChamberCollision.c
    ring
  have hF : ContinuousOn F (Icc p.A u) := fun y hy => (hd y (hA.trans_le hy.1)).continuousAt.continuousWithinAt
  have hD : D p ≤ c*(u-p.A) := by
    unfold D c
    rw [div_mul_cancel₀ _ (sub_pos.mpr hu).ne']
    have hq := h.q0
    rw [div_le_iff₀ (by positivity)]
    have he : 2 ≤ (1+p.A)*(1+p.q) := by
      linarith only [h.large,hq,mul_pos hA hq]
    linarith only [mul_le_mul_of_nonneg_right he h.alpha]
  have hm : StrictMonoOn (fun y => T y-F y) (Icc p.A u) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hT.sub hF)
    rw [interior_Icc]
    intro y hy
    have hy' := hA.trans hy.1
    have h₀ : y ∈ uIcc p.A u := by rw [uIcc_of_le hu.le]; exact Ioo_subset_Icc_self hy
    have he : HasDerivAt T (weighted p y) y := intervalIntegral.integral_hasDerivAt_right
      (hi.mono_set (uIcc_subset_uIcc_left h₀)) (hv.stronglyMeasurableAtFilter isOpen_Ioo y hy)
      (weighted_cont hy')
    change 0 < deriv (fun y => T y-F y) y
    rw [(he.fun_sub (hd _ hy')).deriv,sub_pos]
    have h₁ : p.R y < -c*(u-y) := by
      convert h.chord hu hr hy using 1
      unfold c; ring
    have h₂ : 0 ≤ (1+2*p.q)/y*c*(y-p.A)*(u-y) := by
      have := h.q0
      have := sub_pos.mpr hy.1
      have := sub_pos.mpr hy.2
      positivity
    unfold G weighted η ψ
    rw [amount_eq h.basic]
    apply mul_lt_mul_of_pos_left _ (rpos hy')
    linarith only [hD,h₁,h₂]
  have H := hm ⟨le_rfl,hu.le⟩ ⟨hu.le,le_rfl⟩ hu
  dsimp only [T,F] at H
  rw [intervalIntegral.integral_same,intervalIntegral.integral_of_le hu.le,
    integral_Ioc_eq_integral_Ioo] at H
  obtain ⟨h₀,h₁⟩ := h.endpoints hu hr
  linarith only [H,mul_neg_of_pos_of_neg (rpos (q:=p.q) hA) h₀,
    mul_nonneg (rpos (q:=p.q) (hA.trans hu)).le h₁]



omit h in
private theorem area_pos {A u : ℝ} {F : ℝ → ℝ} (hu : A < u)
    (hc : ContinuousOn F (Icc A u)) (hf : ∀ y ∈ Ioo A u, 0 < F y) :
    0 < ∫ y in Ioo A u, F y := by
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hu.le]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable_of_Icc hu.le) hf hu

private theorem balance {ξ : ℝ → ℝ} (hu : p.A < u)
    (hc : ContinuousOn ξ (Icc p.A u))
    (hm : StrictMonoOn (fun y => ξ y/y) (Ioi 0))
    (hz : (∫ y in Ioo p.A u, r p.q y*ξ y)=0) :
    ∃ n ∈ Ioo p.A u, (∀ y, 0 < y → y < n → ξ y < 0) ∧
      (∀ y, n < y → 0 < ξ y) := by
  have hA := h.basic.apos
  have hu' := hA.trans hu
  have hv : ContinuousOn (fun y => r p.q y*ξ y) (Icc p.A u) :=
    fun y hy => (dr (hA.trans_le hy.1)).continuousAt.continuousWithinAt.mul (hc _ hy)
  have hl {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : ξ y ≤ 0) : ξ x < 0 := by
    have hh := (hm hx (hx.trans hxy) hxy).trans_le (div_nonpos_of_nonpos_of_nonneg hy (hx.trans hxy).le)
    simpa only [zero_mul] using (div_lt_iff₀ hx).mp hh
  have hh {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hx' : 0 ≤ ξ x) : 0 < ξ y := by
    have hh := (div_nonneg hx' hx.le).trans_lt (hm hx (hx.trans hxy) hxy)
    simpa only [zero_mul] using (lt_div_iff₀ (hx.trans hxy)).mp hh
  have ha : ξ p.A < 0 := by
    by_contra! ht
    have he := area_pos hu hv (fun y hy => mul_pos (rpos (hA.trans hy.1)) (hh hA hy.1 ht))
    linarith only [he,hz]
  have hb : 0 < ξ u := by
    by_contra! ht
    have he := area_pos hu hv.neg (fun y hy =>
      neg_pos.mpr (mul_neg_of_pos_of_neg (rpos (hA.trans hy.1)) (hl (hA.trans hy.1) hy.2 ht)))
    simp only [Pi.neg_apply,integral_neg,hz,neg_zero,lt_self_iff_false] at he
  obtain ⟨n,hn,h₀⟩ := intermediate_value_Ioo hu.le hc ⟨ha,hb⟩
  exact ⟨n,hn,fun _ hy ht => hl hy ht h₀.le,fun _ ht => hh (hA.trans hn.1) ht h₀.ge⟩

/-- E orders an r-balanced comparison strictly at the unique zero.
The sign of E at that zero is immaterial. -/
private theorem change {ξ : ℝ → ℝ} {z : ℝ} (H : ChamberAscentRows.Pair p f g l u b)
    (hc : ContinuousOn ξ (Icc p.A u)) (hm : StrictMonoOn (fun y => ξ y/y) (Ioi 0))
    (hz : (∫ y in Ioo p.A u, r p.q y*ξ y)=0)
    (K : Reads (fun y => ChamberLoopBarrier.mass p.q (E f g) y*ξ y) z) : z < 0 := by
  obtain ⟨n,hn,hl,hu⟩ := h.balance H.sectionU hc hm hz
  let F := (Ioo p.A u).indicator (fun y => r p.q y*ξ y)
  have hs : Ioo p.A u ⊆ Ioi 0 := fun y hy => h.basic.apos.trans hy.1
  have N : Reads F 0 := by
    constructor
    · unfold F
      rw [integrableOn_indicator_iff measurableSet_Ioo.nullMeasurableSet,inter_eq_left.mpr hs]
      have hd : ContinuousOn (fun y => r p.q y*ξ y) (Icc p.A u) :=
        fun y hy => (dr (h.basic.apos.trans_le hy.1)).continuousAt.continuousWithinAt.mul (hc _ hy)
      exact hd.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    unfold F
    rw [setIntegral_indicator measurableSet_Ioo,inter_eq_right.mpr hs,hz]
  let G (y : ℝ) := E f g n*F y-r p.q y*E f g y*ξ y
  have J : Reads G (-z) := by
    rw [show -z=E f g n*0+(-1)*z by ring]
    apply linear N K
    intro y; unfold G ChamberLoopBarrier.mass; ring
  have h₁ (y : ℝ) (hy : y ∈ Ioc l p.A) : 0 < G y := by
    have hy' := H.lo.trans hy.1
    have hf : F y=0 := Set.indicator_of_notMem (fun hy' => hy.2.not_gt hy'.1) _
    unfold G; rw [hf,mul_zero,zero_sub,neg_pos]
    exact mul_neg_of_pos_of_neg (mul_pos (rpos hy') (inner H hy)) (hl _ hy' (hy.2.trans_lt hn.1))
  have h₂ (y : ℝ) (hy : y ∈ Ioi 0) : 0 ≤ G y := by
    by_cases hh : y ∈ Ioo p.A u
    · have hf : F y=r p.q y*ξ y := Set.indicator_of_mem hh _
      have he : G y=r p.q y*((E f g n-E f g y)*ξ y) := by unfold G; rw [hf]; ring
      rw [he]
      apply mul_nonneg (rpos hy).le
      have ha : n ∈ Ico p.A u := ⟨hn.1.le,hn.2⟩
      have hb : y ∈ Ico p.A u := ⟨hh.1.le,hh.2⟩
      rcases lt_trichotomy y n with ht | ht | ht
      · exact (mul_pos_of_neg_of_neg (sub_neg.mpr (H.ordering.2 hb ha ht)) (hl _ hy ht)).le
      · simp [ht]
      exact (mul_pos (sub_pos.mpr (H.ordering.2 ha hb ht)) (hu _ ht)).le
    by_cases ht : y ∈ Ioo l u
    · exact (h₁ _ ⟨ht.1,le_of_not_gt (fun h => hh ⟨h,ht.2⟩)⟩).le
    have hf : F y=0 := Set.indicator_of_notMem hh _
    simp only [G,hf,H.outside ht,mul_zero,zero_mul,sub_self,le_refl]
  rw [←neg_pos,←J.2]
  exact pos_integral J.1 h₂ H.lo.le H.sectionL (fun y hy => h₁ y ⟨hy.1,hy.2.le⟩)


private theorem test (H : ChamberAscentRows.Pair p f g l u b) (hr : p.R u=0)
    {z x : ℝ} {P : ℝ → ℝ} (hp : ContinuousOn P (Icc p.A u))
    (hpos : ∀ y, 0 < y → 0 < P y) (ha : AntitoneOn (fun y => P y/y) (Ioi 0))
    (W : Reads (fun y => ChamberLoopBarrier.mass p.q (E f g) y*P y) z)
    (K : Reads (fun y => ChamberLoopBarrier.mass p.q (E f g) y*η p y) x) :
    ∃ c > 0, x < c*z := by
  let V (y : ℝ) := r p.q y*P y
  have hV : ContinuousOn V (Icc p.A u) :=
    fun _ hy => (dr (h.basic.apos.trans_le hy.1)).continuousAt.continuousWithinAt.mul (hp _ hy)
  have hv := area_pos H.sectionU hV (fun y hy =>
    mul_pos (rpos (h.basic.apos.trans hy.1)) (hpos _ (h.basic.apos.trans hy.1)))
  let c := (∫ y in Ioo p.A u, weighted p y)/(∫ y in Ioo p.A u, V y)
  have hc : 0 < c := div_pos (h.right H.sectionU hr) hv
  let ξ (y : ℝ) := η p y-c*P y
  have hh : ContinuousOn ξ (Icc p.A u) := by
    intro y hy
    exact (cont (h.basic.apos.trans_le hy.1)).continuousWithinAt.sub (continuousWithinAt_const.mul (hp _ hy))
  have hm : StrictMonoOn (fun y => ξ y/y) (Ioi 0) := by
    intro y hy t ht hyt
    have h₀ := h.mono hy ht hyt
    have h₁ := mul_le_mul_of_nonneg_left (ha hy ht hyt.le) hc.le
    dsimp only [ξ] at *
    simp only [sub_div,mul_div_assoc]
    linarith only [h₀,h₁]
  have hz : (∫ y in Ioo p.A u, r p.q y*ξ y)=0 := by
    have he : (fun y => r p.q y*ξ y)=fun y => weighted p y-c*V y := by
      funext y; unfold ξ weighted V; ring
    have hG : ContinuousOn (weighted p) (Icc p.A u) :=
      fun _ hy => (weighted_cont (h.basic.apos.trans_le hy.1)).continuousWithinAt
    have h₀ : IntegrableOn (weighted p) (Ioo p.A u) := hG.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have h₁ : IntegrableOn V (Ioo p.A u) := hV.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [he,integral_sub h₀ (h₁.const_mul c),integral_const_mul]
    unfold c
    rw [div_mul_cancel₀ _ hv.ne',sub_self]
  have hξ : Reads (fun y => ChamberLoopBarrier.mass p.q (E f g) y*ξ y) (x-c*z) := by
    rw [show x-c*z=1*x+(-c)*z by ring]
    apply linear K W
    intro y; unfold ξ; ring
  exact ⟨c,hc,sub_neg.mp (h.change H hh hm hz hξ)⟩

end General



/-- Both splitting tests on a loop above the damping section.
No restriction on the first parameter of a weak focus, nor on the
opposite zeros, enters the result. -/
theorem general_loop (hp : General p) (H : ChamberAscentRows.Pair p f g l u b)
    (hr : p.R u=0) (W : Row p.q p.A (E f g) M m d S) :
    0 < M ∧ (p.α=0 → 0 < m) := by
  have hq : p.q < 1/2 := by linarith only [hp.q1]
  have he := H.identity hp.basic hq W
  let X := p.α*dA p.q p.A*S
  have hX : 0 ≤ X := by
    unfold X
    rw [←scale_eq hp.basic]
    exact mul_nonneg (mul_nonneg hp.alpha (hp.dpos hp.basic.apos).le) (H.pole_nonneg hp.q0 hq W)
  have hξ : Reads (fun y => ChamberLoopBarrier.mass p.q (E f g) y*η p y) (X-D p*M) := by
    rw [show X-D p*M=1*X+(-D p)*M by ring]
    apply linear (reads W he) W.nrm
    intro y; unfold η; ring
  constructor
  · have ha : AntitoneOn (fun y : ℝ => 1/y) (Ioi 0) := by
      intro y hy t ht hyt
      exact one_div_le_one_div_of_le hy hyt
    have hb : Reads (fun y => ChamberLoopBarrier.mass p.q (E f g) y*1) M := by
      simpa only [mul_one] using W.nrm
    obtain ⟨c,hc,ht⟩ := hp.test H hr (P:=fun _ => 1) continuousOn_const (fun _ _ => zero_lt_one) ha hb hξ
    have h₀ := add_pos_of_pos_of_nonneg hc hp.Dnonneg
    apply pos_of_mul_pos_right _ h₀.le
    linarith only [ht,hX]
  intro hα
  have ha : AntitoneOn (fun y : ℝ => y/y) (Ioi 0) := by
    intro y hy t ht _
    change t/t ≤ y/y
    change 0 < y at hy
    change 0 < t at ht
    rw [div_self hy.ne',div_self ht.ne']
  obtain ⟨c,hc,ht⟩ := hp.test H hr (P:=fun y => y) continuousOn_id (fun _ hy => hy) ha W.ave hξ
  simp only [D,hα,mul_zero,zero_div,zero_mul,sub_zero] at ht
  exact pos_of_mul_pos_right (hX.trans_lt ht) hc.le

#print axioms general_loop


end
end ChamberLoopMass
