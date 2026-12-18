/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Local copy of ChamberPressure.lean from the manuscript archive.
   Only imports have been renamed. -/
/- First pressure moment and its boundary terms for upper excursions.
   The differential equations use the physical vertical speed. The
   global theorem takes endpoint limits and integrability as inputs. -/
import StrandRefAscent261
import StrandRefCollision261

noncomputable section
open Set Filter MeasureTheory FourCycles FourCycles.Saddle
open ChamberLoopBarrier ChamberCollision
open scoped Topology
namespace ChamberPressure
variable {p : Params} {y q A : ℝ}

theorem dr (hy : 0 < y) :
    HasDerivAt (r q) (-(1+2*q)*r q y/y) y := by
  have hh := (Real.hasDerivAt_rpow_const (p := -(2*q)) (Or.inl hy.ne')).div
    (hasDerivAt_id' y) hy.ne'
  refine hh.congr_deriv ?_
  rw [Real.rpow_sub_one hy.ne']
  unfold r; field_simp; ring

private theorem rpow1 (hy : 0 < y) : y^(1-2*q) = y^(-(2*q))*y := by
  rw [show 1-2*q= -(2*q)+1 by ring,Real.rpow_add_one hy.ne']

theorem bderiv (hy : 0 < y) (ha : y ≠ A) :
    HasDerivAt (B q A) (-(r q y*K q A y)) y := by
  have hh := (Real.hasDerivAt_rpow_const (p := 1-2*q) (Or.inl hy.ne')).fun_div
    ((hasDerivAt_id' y).sub_const A) (sub_ne_zero.mpr ha)
  refine hh.congr_deriv ?_
  unfold r ChamberLoopBarrier.K
  rw [rpow1 hy,show 1-2*q-1= -(2*q) by ring]
  field_simp; ring

private theorem bh (hy : 0 < y) (ha : y ≠ p.A) :
    B p.q p.A y*p.h y=r p.q y*y*(1+y) := by
  have hn := sub_ne_zero.mpr ha
  unfold B r Params.h
  rw [rpow1 hy]
  field_simp

theorem scale_eq (hp : Basic p) : scale p=p.α*dA p.q p.A := by
  have hq := hp.qpos
  have hk : 0 < 1-p.q := sub_pos.mpr hp.qhi
  have hA := hp.apos
  unfold scale dA ChamberCollision.d
  field_simp; ring

theorem amount_eq (hp : Basic p) :
    amount p y = b₁ p.q p.A p.α p.β p.θ*y+
      ChamberAscent.c₁ p.q p.A p.α p.β p.θ-p.β*dminus p.q p.A*delta p.q y := by
  have hq := hp.qpos
  have hk : 0 < 1-p.q := sub_pos.mpr hp.qhi
  have he : ChamberCollision.d p.q p.A (-1)=dminus p.q p.A := by
    unfold ChamberCollision.d dminus
    field_simp; ring
  unfold amount r₀ r₁ rδ
  rw [he]
  unfold b₁ ChamberAscent.c₁ Params.k ChamberCollision.δ delta
  ring

/-- Physical vertical speed, and mechanical adjoint. -/
structure Branch where
  X : ℝ → ℝ
  H : ℝ → ℝ

namespace Branch
variable (f : Branch)
def speedD (p : Params) (y : ℝ) :=
  (1+p.q)*f.X y/y+p.h y+y*p.R y/f.X y
def weightD (p : Params) (y : ℝ) := -p.h y*f.H y/f.X y
structure Motion (p : Params) (y : ℝ) : Prop where
  moves : f.X y ≠ 0
  curve : HasDerivAt f.X (f.speedD p y) y
  adjoint : HasDerivAt f.H (f.weightD p y) y

def Z (p : Params) (y : ℝ) :=
  r p.q y*f.H y*(-(f.X y)^2/y+ChamberCollision.d p.q p.A y*f.X y+U p y)

theorem force (hp : Basic p) (hy : 0 < y) (hm : f.Motion p y) :
    HasDerivAt (f.Z p)
      (r p.q y*f.H y*(amount p y-scale p*y*(1+y)/f.X y)) y := by
  let h₀ := ((hm.curve.fun_pow 2).neg).fun_div (hasDerivAt_id' y) hy.ne'
  let h₁ := (dder hp hy).fun_mul hm.curve
  let h₂ := DU hp hy
  let W := (dr (q := p.q) hy).fun_mul hm.adjoint
  refine (W.fun_mul ((h₀.fun_add h₁).fun_add h₂)).congr_deriv ?_
  have hn := hm.moves
  have hh := DU₀ hp hy
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.neg_apply]
  unfold speedD weightD c
  field_simp
  linear_combination r p.q y*f.H y*y^2*hh

theorem identity (hp : Basic p) (hy : 0 < y) (ha : y ≠ p.A)
    (hm : f.Motion p y) :
    HasDerivAt (f.Z p)
      (r p.q y*f.H y*amount p y+scale p*B p.q p.A y*f.weightD p y) y := by
  refine (f.force hp hy hm).congr_deriv ?_
  unfold weightD
  linear_combination (scale p*f.H y/f.X y)*(bh hy ha)

end Branch

/-- The branch is regular or absent in a neighborhood. -/
def Branch.Live (f : Branch) (p : Params) (y : ℝ) : Prop :=
  f.Motion p y ∨ ∀ᶠ x in 𝓝 y, f.H x=0

theorem Branch.live_identity (f : Branch) (hp : Basic p)
    (hy : 0 < y) (ha : y ≠ p.A) (hb : f.Live p y) :
    HasDerivAt f.H (f.weightD p y) y ∧
    HasDerivAt (f.Z p)
      (r p.q y*f.H y*amount p y+scale p*B p.q p.A y*f.weightD p y) y := by
  rcases hb with hh|hh
  · exact ⟨hh.adjoint,f.identity hp hy ha hh⟩
  have hv : f.H y=0 := hh.self_of_nhds
  have he : f.Z p =ᶠ[𝓝 y] (fun _ => 0) := by
    filter_upwards [hh] with x hx
    simp [Branch.Z,hx]
  simp only [Branch.weightD,hv,mul_zero,zero_mul,zero_div,add_zero]
  exact ⟨(hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq hh,
    (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq he⟩

def E (f g : Branch) (y : ℝ) := f.H y-g.H y
def prim (p : Params) (f g : Branch) (y : ℝ) :=
  f.Z p y-g.Z p y-scale p*B p.q p.A y*(E f g y-E f g p.A)
def integrand (p : Params) (w : ℝ → ℝ) (y : ℝ) :=
  r p.q y*w y*amount p y+scale p*pole p.q p.A w y

theorem primD (hp : Basic p) {f g : Branch}
    (hy : 0 < y) (ha : y ≠ p.A) (hf : f.Live p y) (hg : g.Live p y) :
    HasDerivAt (prim p f g) (integrand p (E f g) y) y := by
  obtain ⟨f₁,f₂⟩ := f.live_identity hp hy ha hf
  obtain ⟨g₁,g₂⟩ := g.live_identity hp hy ha hg
  let h := ((bderiv (q := p.q) hy ha).const_mul (scale p)).fun_mul
    ((f₁.fun_sub g₁).sub_const (E f g p.A))
  refine ((f₂.fun_sub g₂).fun_sub h).congr_deriv ?_
  unfold integrand ChamberLoopBarrier.pole E
  ring

open ChamberAscent
variable {w : ℝ → ℝ} {M m μ s : ℝ}

private theorem integrates (hp : Basic p) (W : Row p.q p.A w M m μ s) :
    Reads (integrand p w)
      (b₁ p.q p.A p.α p.β p.θ*m+c₁ p.q p.A p.α p.β p.θ*M-
       p.β*dminus p.q p.A*μ-p.α*dA p.q p.A*s) := by
  let b := b₁ p.q p.A p.α p.β p.θ
  let a := c₁ p.q p.A p.α p.β p.θ
  let d := p.β*dminus p.q p.A
  let t := p.α*dA p.q p.A
  have he : integrand p w = fun y => (b*first p.q w y+a*mass p.q w y-
      d*ChamberLoopBarrier.moment p.q w y)+t*pole p.q p.A w y := by
    funext y; unfold integrand first ChamberLoopBarrier.moment mass b a d t
    rw [amount_eq hp,scale_eq hp]; ring
  rw [he]
  have h₁ := W.ave.1.const_mul b
  have h₂ := W.nrm.1.const_mul a
  have h₃ := W.smooth.1.const_mul d
  have h₄ := W.reg.1.const_mul t
  refine ⟨(((h₁.add h₂).sub h₃).add h₄),?_⟩
  have h₅ : IntegrableOn (fun y => b*first p.q w y+a*mass p.q w y) (Ioi 0) := h₁.add h₂
  have h₆ : IntegrableOn (fun y => b*first p.q w y+a*mass p.q w y-d*ChamberLoopBarrier.moment p.q w y) (Ioi 0) := h₅.sub h₃
  rw [integral_add h₆ h₄,integral_sub h₅ h₃,integral_add h₁ h₂,
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,
    W.ave.2,W.nrm.2,W.smooth.2,W.reg.2]
  dsimp only [b,a,d,t]; ring

/-- A paired branch with any number of countably many exceptional
rows. At turns and saddles only the regularized sum must be continuous. -/
structure Joined (p : Params) (f g : Branch) : Prop where
  legs : ∃ s : Set ℝ, s.Countable ∧ ∀ y ∈ Ioi 0 \ s, f.Live p y ∧ g.Live p y
  continuity : ContinuousOn (prim p f g) (Ici 0)
  closes : Tendsto (prim p f g) atTop (𝓝 (prim p f g 0))

theorem first_moment (hp : Basic p) {f g : Branch}
    (hd : Joined p f g) (W : Row p.q p.A (E f g) M m μ s) :
    Identity p.q p.A p.α p.β p.θ M m μ s := by
  have hi := integrates hp W
  obtain ⟨t,ht,hm⟩ := hd.legs
  let F := prim p f g
  let J := integrand p (E f g)
  have hf : ∀ b : ℝ, 0 ≤ b → (∫ y in 0..b, J y)=F b-F 0 := by
    intro b hb
    apply integral_eq_of_hasDerivAt_off_countable_of_le F J hb (ht.insert p.A)
    · exact hd.continuity.mono Icc_subset_Ici_self
    · intro y hy
      obtain ⟨ha,hh⟩ := not_or.mp hy.2
      have hl := hm y ⟨hy.1.1,hh⟩
      exact primD hp hy.1.1 ha hl.1 hl.2
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr
      (hi.1.mono_set (fun _ h => h.1))
  have hT : Tendsto (fun b : ℝ => ∫ y in 0..b, J y) atTop (𝓝 (F 0-F 0)) := by
    apply (hd.closes.sub_const (F 0)).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
    exact (hf b hb).symm
  have hh := tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hi.1 tendsto_id) hT
  rw [sub_self,hi.2] at hh
  unfold Identity
  linarith only [hh]

variable {l u e h : ℝ} {f g : Branch}

structure Branch.Curve (f : Branch) (p : Params) (l u : ℝ) : Prop where
  motion : ∀ y ∈ Ioo l u, f.Motion p y
  outside : ∀ y ∉ Ioo l u, f.H y=0

structure Branch.Turn (f : Branch) (l u e h : ℝ) : Prop where
  speed : Tendsto f.X (𝓝[Ioo l u] e) (𝓝 0)
  common : Tendsto f.H (𝓝[Ioo l u] e) (𝓝 h)

structure Branch.Saddle (f : Branch) (p : Params) (l u e : ℝ) : Prop where
  speed : Tendsto f.X (𝓝[Ioo l u] e) (𝓝 0)
  velocity : Tendsto (fun y => f.X y*f.H y) (𝓝[Ioo l u] e) (𝓝 0)
  force : Tendsto (fun y => p.R y*f.H y) (𝓝[Ioo l u] e) (𝓝 0)

def End (p : Params) (f g : Branch) (l u e : ℝ) : Prop :=
  (∃ h, f.Turn l u e h ∧ g.Turn l u e h) ∨ (f.Saddle p l u e ∧ g.Saddle p l u e)

theorem section_cont (hp : Basic p)
    (hf : f.Live p p.A) (hg : g.Live p p.A) :
    ContinuousAt (prim p f g) p.A := by
  have ho (b : Branch) (hb : b.Live p p.A) :
      ContinuousAt (b.Z p) p.A ∧ HasDerivAt b.H 0 p.A := by
    rcases hb with hd|hd
    · exact ⟨(b.force hp hp.apos hd).continuousAt, by
        simpa [Branch.weightD,Params.h] using hd.adjoint⟩
    have he : b.Z p =ᶠ[𝓝 p.A] (fun _ => 0) := by
      filter_upwards [hd] with x hx
      simp [Branch.Z,hx]
    exact ⟨continuousAt_const.congr_of_eventuallyEq he,
      (hasDerivAt_const p.A (0:ℝ)).congr_of_eventuallyEq hd⟩
  obtain ⟨f₁,f₂⟩ := ho f hf
  obtain ⟨g₁,g₂⟩ := ho g hg
  have hd : HasDerivAt (E f g) 0 p.A := by
    unfold E
    simpa only [sub_zero] using f₂.fun_sub g₂
  have he : prim p f g=fun y => f.Z p y-g.Z p y-
      scale p*y^(1-2*p.q)*dslope (E f g) p.A y := by
    funext y
    rcases eq_or_ne y p.A with h|h
    · subst y
      simp [prim,hd.deriv]
    rw [dslope_of_ne _ h,slope_def_field,prim,B]
    ring
  rw [he]
  exact (f₁.sub g₁).sub ((continuousAt_const.mul
    (Real.continuousAt_rpow_const _ _ (Or.inl hp.apos.ne'))).mul
    (continuousAt_dslope_same.mpr hd.differentiableAt))

def Branch.flux (f : Branch) (p : Params) (y : ℝ) :=
  f.Z p y - scale p*B p.q p.A y*f.H y

theorem saddle_value (hp : Basic p) (hy : 0 < y) (hn : y ≠ p.A) (f : Branch) :
    f.flux p y = r p.q y*(-(f.X y*f.H y)*f.X y/y +
      ChamberCollision.d p.q p.A y*(f.X y*f.H y) +
      y*ChamberCollision.d p.q p.A y*(p.R y*f.H y)/p.h y) := by
  have hnh : p.h y ≠ 0 := div_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr hn) (by positivity)) hy.ne'
  unfold Branch.flux Branch.Z
  field_simp
  linear_combination -y*f.H y*r p.q y*(DU₀ hp hy) - y*scale p*f.H y*(bh hy hn)

theorem Branch.Saddle.limit (hf : f.Saddle p l u e) (hp : Basic p)
    (he : 0 < e) (hn : e ≠ p.A) :
    Tendsto (f.flux p) (𝓝[Ioo l u] e) (𝓝 0) := by
  have hnh : p.h e ≠ 0 := div_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr hn) (by positivity)) he.ne'
  have hh : ContinuousAt p.h e := by
    unfold Params.h
    fun_prop (disch := positivity)
  have hi : Tendsto (fun x : ℝ => x) (𝓝[Ioo l u] e) (𝓝 e) := continuousWithinAt_id
  have hr := (dr (q := p.q) he).continuousAt.tendsto.comp hi
  have hd := (dder hp he).continuousAt.tendsto.comp hi
  have h₁ := ((hf.velocity.neg.mul hf.speed).div hi he.ne').add (hd.mul hf.velocity)
  have h₂ := ((hi.mul hd).mul hf.force).div (hh.tendsto.comp hi) hnh
  have h₃ := hr.mul (h₁.add h₂)
  simp only [neg_zero,zero_div,mul_zero,add_zero] at h₃
  apply h₃.congr'
  filter_upwards [hi.eventually (eventually_gt_nhds he),hi.eventually (eventually_ne_nhds hn)]
    with y hy hA
  exact (saddle_value hp hy hA f).symm

theorem Branch.Turn.limit (hf : f.Turn l u e h) (hp : Basic p)
    (he : 0 < e) (hn : e ≠ p.A) :
    Tendsto (f.flux p) (𝓝[Ioo l u] e)
      (𝓝 (r p.q e*h*U p e-scale p*B p.q p.A e*h)) := by
  have hi : Tendsto (fun x : ℝ => x) (𝓝[Ioo l u] e) (𝓝 e) := continuousWithinAt_id
  have hr := (dr (q := p.q) he).continuousAt.tendsto.comp hi
  have hd := (dder hp he).continuousAt.tendsto.comp hi
  have hU := (DU hp he).continuousAt.tendsto.comp hi
  have hB := (bderiv (q := p.q) he hn).continuousAt.tendsto.comp hi
  have h₁ := ((((hf.speed.pow 2).neg.div hi he.ne').add (hd.mul hf.speed)).add hU)
  have h₂ := ((hr.mul hf.common).mul h₁).sub ((hB.const_mul (scale p)).mul hf.common)
  simp only [zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,mul_zero,zero_add] at h₂
  exact h₂

private theorem inside (p : Params) (f g : Branch) : prim p f g =
    fun y => f.flux p y-g.flux p y+scale p*B p.q p.A y*E f g p.A := by
  funext y; unfold prim Branch.flux E; ring

theorem outside (hf : f.Curve p l u) (hg : g.Curve p l u) (hy : y ∉ Ioo l u) :
    prim p f g y=scale p*B p.q p.A y*E f g p.A := by
  rw [inside]
  simp [Branch.flux,Branch.Z,hf.outside _ hy,hg.outside _ hy]

theorem End.cont (b : End p f g l u e) (hf : f.Curve p l u) (hg : g.Curve p l u)
    (hp : Basic p) (he : 0 < e) (hn : e ≠ p.A) (hout : e ∉ Ioo l u) :
    ContinuousAt (prim p f g) e := by
  have h : Tendsto (fun y => f.flux p y-g.flux p y) (𝓝[Ioo l u] e) (𝓝 0) := by
    rcases b with ⟨c,hf',hg'⟩|⟨hf',hg'⟩
    · simpa only [sub_self] using (hf'.limit hp he hn).sub (hg'.limit hp he hn)
    simpa only [sub_self] using (hf'.limit hp he hn).sub (hg'.limit hp he hn)
  have hc : ContinuousAt (fun y => scale p*B p.q p.A y*E f g p.A) e :=
    (continuousAt_const.mul (bderiv he hn).continuousAt).mul continuousAt_const
  have hi : ContinuousWithinAt (prim p f g) (Ioo l u) e := by
    unfold ContinuousWithinAt
    rw [outside hf hg hout,inside]
    simpa only [zero_add] using h.add hc.continuousWithinAt
  have hx : ContinuousWithinAt (prim p f g) (Ioo l u)ᶜ e :=
    hc.continuousWithinAt.congr_of_mem (fun _ hy => outside hf hg hy) hout
  simpa only [union_compl_self,continuousWithinAt_univ] using hi.union hx

theorem Branch.Curve.live (hf : f.Curve p l u) (hl : y ≠ l) (hu : y ≠ u) :
    f.Live p y := by
  rcases lt_or_gt_of_ne hl with ht|ht
  · right
    filter_upwards [eventually_lt_nhds ht] with y hy
    exact hf.outside _ (fun h => hy.asymm h.1)
  rcases lt_or_gt_of_ne hu with hs|hs
  · exact Or.inl (hf.motion _ ⟨ht,hs⟩)
  right
  filter_upwards [eventually_gt_nhds hs] with y hy
  exact hf.outside _ (fun h => hy.asymm h.2)

private theorem blim (hq : 0 < q) : Tendsto (B q A) atTop (𝓝 0) := by
  have H : Tendsto (fun y : ℝ => y^(-(2*q))/(1-A*y⁻¹)) atTop (𝓝 (0/(1-A*0))) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < 2*q)).div
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_atTop_zero)) (by simp)
  simp only [zero_div] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (max 0 A)] with y hy
  have h0 := (le_max_left 0 A).trans_lt hy
  have ha := (le_max_right 0 A).trans_lt hy
  unfold B
  rw [rpow1 h0,show 1-A*y⁻¹=(y-A)/y by field_simp]
  field_simp

theorem bzero (ha : 0 < A) (hq : q < 1/2) :
    B q A 0 = 0 ∧ ContinuousAt (B q A) 0 := by
  have h : 0 < 1-2*q := by linarith
  constructor
  · unfold B
    rw [Real.zero_rpow h.ne',zero_div]
  exact (Real.continuousAt_rpow_const _ _ (Or.inr h.le)).div
    (continuousAt_id.sub continuousAt_const) (by simp;exact ha.ne')

theorem joined_finite (hp : Basic p) (hq : p.q < 1/2)
    (hl : 0 < l) (ha : l < p.A) (hu : p.A < u)
    (hf : f.Curve p l u) (hg : g.Curve p l u)
    (h₀ : End p f g l u l) (h₁ : End p f g l u u) :
    Joined p f g := by
  have hb := bzero hp.apos hq
  have hc : ContinuousAt (fun y => scale p*B p.q p.A y*E f g p.A) 0 :=
    (continuousAt_const.mul hb.2).mul continuousAt_const
  have hz : prim p f g 0=0 := by
    rw [outside hf hg (fun h => hl.asymm h.1),hb.1,mul_zero,zero_mul]
  constructor
  · refine ⟨{l,u},(countable_singleton u).insert l,?_⟩
    intro y hy
    obtain ⟨hyl,hyu⟩ := not_or.mp hy.2
    exact ⟨hf.live hyl hyu,hg.live hyl hyu⟩
  · intro y hy
    apply ContinuousAt.continuousWithinAt
    rcases lt_or_eq_of_le (show 0 ≤ y from hy) with hy|hy
    swap
    · subst y
      apply hc.congr_of_eventuallyEq
      filter_upwards [eventually_lt_nhds hl] with y hy
      exact outside hf hg (fun h => hy.asymm h.1)
    rcases eq_or_ne y l with rfl|hyl
    · exact h₀.cont hf hg hp hl ha.ne (by simp)
    rcases eq_or_ne y u with rfl|hyu
    · exact h₁.cont hf hg hp (hp.apos.trans hu) hu.ne' (by simp)
    have h₁ := hf.live hyl hyu
    have h₂ := hg.live hyl hyu
    rcases eq_or_ne y p.A with rfl|hne
    · exact section_cont hp h₁ h₂
    exact (primD hp hy hne h₁ h₂).continuousAt
  rw [hz]
  have h := ((blim (A := p.A) hp.qpos).const_mul (scale p)).mul_const (E f g p.A)
  simp only [mul_zero,zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop u] with y hy
  exact (outside hf hg (fun h => hy.asymm h.2)).symm

/-- Pull back a time-parametrized trajectory and its mechanical
    adjoint by any local section-time inverse. -/
def Branch.ofTime (p : Params) (z : ℝ → Plane) (W t : ℝ → ℝ) : Branch where
  X := fun y => ChamberCollision.Q p (z (t y))
  H := fun y => W (t y)

theorem Branch.motion_of_time (hp : Basic p) (hy : 0 < y)
    {z : ℝ → Plane} {W t : ℝ → ℝ}
    (hz : HasDerivAt z (p.field.eval (z (t y))) (t y))
    (hadj : HasDerivAt W (-p.h y * W (t y)) (t y)) (ht : ContinuousAt t y)
    (hrow : ∀ᶠ x in 𝓝 y, (z (t x)).2=x)
    (hn : ChamberCollision.Q p (z (t y)) ≠ 0) :
    (ofTime p z W t).Motion p y := by
  let Q := ChamberCollision.Q p (z (t y))
  have hY : HasDerivAt (fun s => (z s).2) (p.field.eval (z (t y))).2 (t y) := by
    simpa using hz.hasFDerivAt.snd.hasDerivAt
  have hX : HasDerivAt (fun s => (z s).1) (p.field.eval (z (t y))).1 (t y) := by
    simpa using hz.hasFDerivAt.fst.hasDerivAt
  have he : (z (t y)).2=y := hrow.self_of_nhds
  have hh : HasDerivAt t Q⁻¹ y :=
    HasDerivAt.of_local_left_inverse ht (hY.congr_deriv (Q_eq p _)) hn hrow
  have hQ : HasDerivAt (fun s => ChamberCollision.Q p (z s))
      ((1+p.q)*Q^2/y+p.h y*Q+y*p.R y) (t y) := by
    refine ((hX.fun_mul hY).add_const (p.A*p.t)).congr_deriv ?_
    have hq := hp.qpos
    rw [p.field_eval,p.R_expand hy.ne']
    unfold Q ChamberCollision.Q Params.h Params.t
    rw [he]
    field_simp; ring
  refine ⟨hn,(hQ.comp y hh).congr_deriv ?_,(hadj.comp y hh).congr_deriv ?_⟩
  · change _=(1+p.q)*Q/y+p.h y+y*p.R y/Q
    have hne : Q ≠ 0 := hn
    field_simp
  rfl

/-- A missing descending branch, for a graph across the whole half-axis. -/
def quiet : Branch := ⟨fun _ => 0,fun _ => 0⟩

theorem joined_mixed (hp : Basic p) (hq : p.q < 1/2)
    (hf : ∀ y ∈ Ioi 0, f.Motion p y)
    (lo : Tendsto (f.flux p) (𝓝[>] 0) (𝓝 0))
    (hi : Tendsto (f.flux p) atTop (𝓝 0)) :
    Joined p f quiet := by
  have he : prim p f quiet=fun y => f.flux p y+scale p*B p.q p.A y*f.H p.A := by
    rw [inside]
    funext y; simp [E,quiet,Branch.flux,Branch.Z]
  have hv (y : ℝ) : quiet.Live p y := Or.inr (.of_forall (fun _ => rfl))
  have hz := bzero hp.apos hq
  have h₀ : prim p f quiet 0=0 := by simp [prim,Branch.Z,r,hz.1]
  constructor
  · exact ⟨∅,countable_empty,fun y h => ⟨Or.inl (hf _ h.1),hv y⟩⟩
  · intro y hy
    rcases lt_or_eq_of_le (show 0 ≤ y from hy) with hy|hy
    · apply ContinuousAt.continuousWithinAt
      rcases eq_or_ne y p.A with rfl|hn
      · exact section_cont hp (Or.inl (hf _ hy)) (hv _)
      exact (primD hp hy hn (Or.inl (hf _ hy)) (hv _)).continuousAt
    subst y
    have h : ContinuousWithinAt (prim p f quiet) (Ioi 0) 0 := by
      unfold ContinuousWithinAt
      rw [h₀,he]
      have h := (hz.2.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
      simpa only [hz.1,mul_zero,zero_mul,add_zero] using
        lo.add ((h.const_mul (scale p)).mul_const (f.H p.A))
    exact h.insert.mono (by intro x hx; rcases (show 0 ≤ x from hx).eq_or_lt with h|h
                            · exact Or.inl h.symm
                            exact Or.inr h)
  rw [h₀,he]
  simpa only [mul_zero,zero_mul,add_zero] using
    hi.add (((blim (A := p.A) hp.qpos).const_mul (scale p)).mul_const (f.H p.A))
end ChamberPressure
