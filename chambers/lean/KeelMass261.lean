/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import StrandRefSingleLoop261

/-! The integral comparison of ChamberLoopMass adapted to
the positive weight y+z. The saddle and branch estimators
are reused with a reduced constant term. -/
namespace ChamberKeel
noncomputable section
open Set Filter MeasureTheory FourCycles
open ChamberPressure ChamberLoopBarrier ChamberAscent
open ChamberLoopMass (ψ General)
open scoped Topology
variable {p : Params} {q A α β θ x y n : ℝ}
def Z (p:Params):=2*p.q/(1+3*p.q)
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


def D (p:Params):=c₁ p.q p.A p.α p.β p.θ-Z p*b₁ p.q p.A p.α p.β p.θ
def η (p : Params) (y : ℝ) := ψ p.q p.A p.α p.β p.θ y-D p
structure Limit (p:Params):Prop extends General p where
  tall:2≤p.A
namespace Limit
variable (h:Limit p)
include h
private theorem basic : ChamberCollision.Basic p :=
  ⟨zero_lt_one.trans h.large,h.q0,by linarith only [h.q1]⟩

private theorem theta : 0 < p.θ := by
  have hh := h.C
  have hq := h.q0
  have hk := sub_pos.mpr h.basic.qhi
  unfold Params.θ Params.k
  positivity


theorem zp:0<Z p:=by have :=h.q0;unfold Z;positivity
theorem back:0<p.β:=by linarith only [h.beta₁,h.theta]
theorem dm:0<dminus p.q p.A:=by
  have hq:=h.q0
  have hk:=sub_pos.mpr h.basic.qhi
  unfold dminus;rw [sub_pos,div_lt_div_iff₀ (by positivity) (by positivity)]
  have hh:1+p.q<p.A*(1-p.q):=by linarith only [h.q1,mul_nonneg (sub_nonneg.mpr h.tall) hk.le]
  linarith only [mul_lt_mul_of_pos_left hh hq]
theorem constant:D p≤2*p.α/(1+p.q):=by
  have hq:=h.q0
  have hk:=sub_pos.mpr h.basic.qhi
  have ha:=sub_pos.mpr h.large
  have ht:=h.theta
  have hb:=h.back
  have hp:=h.alpha
  have hh:0≤b₁ p.q p.A p.α p.β p.θ:=by unfold b₁;positivity
  have he:2*p.θ*p.A/(1+p.q)≤2*p.β/(1-p.q):=by
    apply div_le_div₀ (by positivity) (by linarith only [h.beta₂,ht]) hk (by linarith only [hq])
  unfold D c₁
  linarith only [he,mul_nonneg h.zp.le hh]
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


theorem mono:StrictMonoOn (fun y=>η p y/(y+Z p)) (Ioi 0):=by
  have hq:=h.q0
  have hh:=h.zp
  have hd:0<2*p.q-(1+2*p.q)*Z p:=by
    unfold Z;field_simp;linarith only [sq_pos_of_pos hq]
  have he(y:ℝ)(hy:0<y):η p y/(y+Z p)=b₁ p.q p.A p.α p.β p.θ-p.β*dminus p.q p.A*
      ((1+2*p.q+(2*p.q-(1+2*p.q)*Z p)/(y+Z p))/(1+y)^2):=by
    unfold η ψ D delta
    field_simp;ring
  intro x hx y hy hxy
  change 0<x at hx
  change 0<y at hy
  dsimp only;rw [he x hx,he y hy]
  have hm:=mul_pos h.back h.dm
  gcongr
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
    apply le_trans h.constant
    unfold c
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
    (hm : StrictMonoOn (fun y => ξ y/(y+Z p)) (Ioi 0))
    (hz : (∫ y in Ioo p.A u, r p.q y*ξ y)=0) :
    ∃ n ∈ Ioo p.A u, (∀ y, 0 < y → y < n → ξ y < 0) ∧
      (∀ y, n < y → 0 < ξ y) := by
  have hA := h.basic.apos
  have hu' := hA.trans hu
  have hv : ContinuousOn (fun y => r p.q y*ξ y) (Icc p.A u) :=
    fun y hy => (dr (hA.trans_le hy.1)).continuousAt.continuousWithinAt.mul (hc _ hy)
  have hl {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : ξ y ≤ 0) : ξ x < 0 := by
    have hh := (hm hx (hx.trans hxy) hxy).trans_le (div_nonpos_of_nonpos_of_nonneg hy (add_pos (hx.trans hxy) h.zp).le)
    simpa only [zero_mul] using (div_lt_iff₀ (add_pos hx h.zp)).mp hh
  have hh {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hx' : 0 ≤ ξ x) : 0 < ξ y := by
    have hh := (div_nonneg hx' (add_pos hx h.zp).le).trans_lt (hm hx (hx.trans hxy) hxy)
    simpa only [zero_mul] using (lt_div_iff₀ (add_pos (hx.trans hxy) h.zp)).mp hh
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
    (hc : ContinuousOn ξ (Icc p.A u)) (hm : StrictMonoOn (fun y => ξ y/(y+Z p)) (Ioi 0))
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
    (hpos : ∀ y, 0 < y → 0 < P y) (ha : AntitoneOn (fun y => P y/(y+Z p)) (Ioi 0))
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
  have hm : StrictMonoOn (fun y => ξ y/(y+Z p)) (Ioi 0) := by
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


theorem price (H : ChamberAscentRows.Pair p f g l u b)
    (hr : p.R u=0) (W : Row p.q p.A (E f g) M m d S)
    (I:Identity p.q p.A p.α p.β p.θ M m d S)
    (hh:D p*M≤p.α*dA p.q p.A*S):0<m+Z p*M:=by
  let X := p.α*dA p.q p.A*S
  have hξ : Reads (fun y => ChamberLoopBarrier.mass p.q (E f g) y*η p y) (X-D p*M) := by
    rw [show X-D p*M=1*X+(-D p)*M by ring]
    apply linear (reads W I) W.nrm
    intro y; unfold η; ring
  have ha : AntitoneOn (fun y : ℝ => (y+Z p)/(y+Z p)) (Ioi 0) := by
    intro y hy t ht _
    dsimp only;rw [div_self (add_pos hy h.zp).ne',div_self (add_pos ht h.zp).ne']
  have hw:Reads (fun y=>ChamberLoopBarrier.mass p.q (E f g) y*(y+Z p)) (m+Z p*M):=by
    rw [show m+Z p*M=1*m+Z p*M by ring]
    apply linear W.ave W.nrm
    intro y;unfold first;ring
  obtain ⟨c,hc,ht⟩ := h.test H hr (P:=fun y => y+Z p) (continuousOn_id.add continuousOn_const)
    (fun _ hy => add_pos hy h.zp) ha hw hξ
  exact pos_of_mul_pos_right ((sub_nonneg.mpr hh).trans_lt ht) hc.le
end Limit
end
end ChamberKeel