/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import FourCycles.StableNodeReturn
import FourCycles.SmallSimple
import FourCycles.GenericFourRay

/-!
Under a strictly positive horizontal drive, the descending launch
speed of a simple repelling cycle decreases. This gives an initial
interior match below the old repelling launch. In the opposite-root
strong sink range there are at most two cycles in the upper nest
and two distinct returns there must be simple. Parts of these proofs
adapt StableVariation.lean, StableSection.lean, StableMoment.lean,
StableProgress.lean, StableEntry.lean, StableOpposite.lean,
StableNodeReturn.lean and OrderedFour.lean in agerko1729/hilbert-16-quadratic
at 6d37592575d94f88fe62dfdfc4c5bff25506a7fd.
-/
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace ChamberInputs.DriveTest
open FourCycles FourCycles.One.Stable FourCycles.Confinement

variable {p : Params} {g : Drive} {c x : ℝ}

private theorem event {f : ℝ × ℝ → ℝ} {p : ℝ} {s : ℝ}
    (hf : AnalyticAt ℝ f (p, s)) (hd : deriv (fun t => f (p, t)) s ≠ 0) :
    ∃ τ : ℝ → ℝ, τ p = s ∧ AnalyticAt ℝ τ p ∧
      (∀ᶠ q in 𝓝 p, f (q, τ q) = f (p, s)) ∧
      (∀ᶠ a in 𝓝 (p, s), f a = f (p, s) ↔ τ a.1 = a.2) := by
  have hc := hf.contDiffAt (n := ω)
  have hh : HasDerivAt (fun t => f (p, t)) (fderiv ℝ f (p, s) (0, 1)) s :=
    hf.differentiableAt.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s p).prodMk (hasDerivAt_id s))
  rw [hh.deriv] at hd
  have hi : (fderiv ℝ f (p, s) ∘L .inr ℝ ℝ ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hd), ?_⟩
    ext
    simp
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  exact ⟨hc.implicitFunction hn hi, hc.implicitFunction_apply_self hn hi,
    (hc.contDiffAt_implicitFunction hn hi).analyticAt, hc.eventually_apply_implicitFunction hn hi,
    hc.eventually_apply_eq_iff_implicitFunction hn hi⟩


private theorem mixed {f : Plane → Plane} {w : Plane} {ψ : ℝ → Plane} {t : ℝ} {u v : Plane}
    (hs : ContDiffAt ℝ 2 f w) (dψ : HasDerivAt ψ u t) (e : ψ t = w) :
    HasDerivAt (fun s => fderiv ℝ f (ψ s) v) (fderiv ℝ (fderiv ℝ f) w u v) t := by
  have hc : ContDiffAt ℝ 1 (fderiv ℝ f) w := hs.fderiv_right (by norm_num)
  have hd := (hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq t dψ e.symm
  simpa only [Function.comp_apply,map_zero,add_zero] using hd.clm_apply (hasDerivAt_const t v)

private theorem column {f : Plane → Plane} {t : ℝ}
    (hc : ContDiffAt ℝ 2 f (c,t))
    (hode : ∀ᶠ w in 𝓝 (c,t),
      HasDerivAt (fun s => f (w.1,s)) ((g.shift p w.1).field.eval (f w)) w.2) :
    let ξ := fun u => fderiv ℝ f (c,u) (1,0)
    let F := (g.shift p c).field
    HasDerivAt ξ (Retention.jac F (f (c,t)) (ξ t) + (g.eval (f (c,t)).2,0)) t := by
  let F := (g.shift p c).field
  have hs : IsSymmSndFDerivAt ℝ f (c,t) := hc.isSymmSndFDerivAt (by simp)
  have h₁ := (hasDerivAt_id c).prodMk (hasDerivAt_const c t)
  have h₂ := (hasDerivAt_const t c).prodMk (hasDerivAt_id t)
  have hm := mixed (v := (1,0)) hc h₂ rfl
  have hn := mixed (v := (0,1)) hc h₁ rfl
  have heq : ∀ᶠ u in 𝓝 c, fderiv ℝ f (u,t) (0,1) =
      F.eval (f (u,t)) + (u-c) • ((g.eval (f (u,t)).2,0) : Plane) := by
    filter_upwards [h₁.continuousAt.eventually hode,
      h₁.continuousAt.eventually (hc.eventually (by simp))] with u hu hd
    have hx := (hd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t u).prodMk (hasDerivAt_id t))
    rw [show fderiv ℝ f (u,t) (0,1) = (g.shift p u).field.eval (f (u,t)) from hx.unique hu]
    exact g.field_shift p c u _
  have hψ := (hc.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt c h₁
  have hd := Retention.field_rate F hψ
  have hy := (((g.smooth.differentiable (by simp)) _).comp c hψ.differentiableAt.snd).hasDerivAt.prodMk
    (hasDerivAt_const c (0:ℝ))
  have ht := hd.add (((hasDerivAt_id c).sub_const c).smul hy)
  have hr := hn.unique (ht.congr_of_eventuallyEq heq)
  simp only [Function.comp_apply,id_eq,sub_self,zero_smul,one_smul,zero_add] at hr
  rw [hs (0,1) (1,0),hr] at hm
  exact hm

/-- The variational wedge, corrected by a primitive vanishing at A,
is strictly positive along an entire closed repelling branch. -/
theorem corrected_wedge (h : Variation.Trajectory p) (ha : 0 < p.A ∧ 0 < p.q)
    (hg : ∀ y > 0, 0 < g.eval y) (hq : 0 < h.Q 0) (hn : h.w h.T < 1)
    {ξ : ℝ → Plane}
    (dξ : ∀ t ∈ Icc 0 h.T, HasDerivAt ξ
      (Retention.jac p.field (h.z t) (ξ t) + (g.eval (h.y t),0)) t)
    (he : wedge (p.field.eval (h.z h.T)) (ξ h.T) = wedge (p.field.eval (h.z 0)) (ξ 0)) :
    ∀ t ∈ Icc 0 h.T, 0 < wedge (p.field.eval (h.z t)) (ξ t) + g.primitive p (h.y t) := by
  let k := fun t => h.w t * (p.h (h.y t) * g.primitive p (h.y t))
  have hc : ContinuousOn k (Icc 0 h.T) := by
    intro t ht
    have hv := (h.y_rate t ht).continuousAt
    have hm := (g.primitive_deriv p ha.1 (h.upper t ht)).continuousAt.comp_of_eq hv rfl
    have hd : ContinuousAt (p.h ∘ h.y) t := by
      exact ((hv.sub continuousAt_const).mul (continuousAt_const.add hv)).div hv (h.upper t ht).ne'
    exact ((h.weight t ht).continuousAt.mul (hd.mul hm)).continuousWithinAt
  have hp : 0 < ∫ t in 0..h.T, k t := by
    have hk (t : ℝ) (ht : t ∈ Icc 0 h.T) (hn : h.y t ≠ p.A) : 0 < k t :=
      mul_pos (h.positive t ht) (g.primitive_sign p ha.1 hg (h.upper t ht) hn)
    refine intervalIntegral.integral_pos h.pos hc ?_ ?_
    · intro t ht
      by_cases he : h.y t = p.A
      · simp [k,he,Params.h]
      exact (hk _ (Ioc_subset_Icc_self ht) he).le
    · obtain ⟨s,hs,hne⟩ := h.off_of_rising hq
      exact ⟨s,hs,hk s hs hne⟩
  let A := fun t => wedge (p.field.eval (h.z t)) (ξ t) + g.primitive p (h.y t)
  let B := fun t => -h.w t * A t
  have h₀ : 0 ∈ Icc 0 h.T := ⟨le_rfl,h.pos.le⟩
  have h₁ : h.T ∈ Icc 0 h.T := ⟨h.pos.le,le_rfl⟩
  have dB (t : ℝ) (ht : t ∈ Icc 0 h.T) : HasDerivAt B (k t) t := by
    have hve := Retention.variation_rate p.field (h.solution t ht) (dξ t ht)
    have hpr := (g.primitive_deriv p ha.1 (h.upper t ht)).comp t (h.y_rate t ht)
    refine (((h.weight t ht).neg).mul (hve.add hpr)).congr_deriv ?_
    rw [h.trace_eq_general ha t ht]
    dsimp [wedge,k,Variation.Trajectory.Q,Variation.Trajectory.y,Field.eval]
    ring
  have hmono : MonotoneOn B (Icc 0 h.T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (dB t ht).continuousAt.continuousWithinAt)
      (fun t ht => (dB t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    have hi := interior_subset ht
    rw [(dB t hi).deriv]
    by_cases he : h.y t = p.A
    · simp [k,he,Params.h]
    exact (mul_pos (h.positive t hi) (g.primitive_sign p ha.1 hg (h.upper t hi) he)).le
  rw [←uIcc_of_le h.pos.le] at hc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => dB t (by rwa [uIcc_of_le h.pos.le] at ht)) hc.intervalIntegrable] at hp
  have hcl : A h.T = A 0 := by
    unfold A
    rw [he,show h.y h.T = h.y 0 from congrArg Prod.snd h.closed]
  have ha0 : 0 < A h.T := by
    unfold B at hp
    rw [h.start,←hcl] at hp
    exact pos_of_mul_pos_right (show 0 < (1-h.w h.T)*A h.T by linarith only [hp]) (sub_nonneg.mpr hn.le)
  intro t ht
  have hv : B t < 0 := (hmono ht h₁ ht.2).trans_lt
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (h.positive h.T h₁)) ha0)
  exact pos_of_mul_neg_right hv (neg_nonpos.mpr (h.positive t ht).le)

private theorem pos_right {f : ℝ → ℝ} (hz : f x = 0) (hd : 0 < deriv f x) :
    ∀ᶠ s in 𝓝[>] x, 0 < f s := by
  have pos := eventually_nhdsWithin_sign_eq_of_deriv_pos hd hz
  filter_upwards [pos.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hi hs
  exact sign_eq_one_iff.mp (hi.trans (sign_pos (sub_pos.mpr hs)))

private theorem descending_hit {F : Field} {z : ℝ → Plane} {T : ℝ} {v : Plane}
    (hT : 0 < T) (hz : ∀ t ∈ Icc 0 T, HasDerivAt z (F.eval (z t)) t)
    (hcl : z T = z 0) (L : Loop F) (hL : z 0 ∈ range L.z) (hv : v ∈ range L.z)
    (hne : v ≠ z 0) : ∃ t ∈ Ioo 0 T, z t = v := by
  obtain ⟨s,hs⟩ := hL
  let q := fun t => L.z (t+s)
  have hq : F.Solution q := L.ode.shift s
  have he : EqOn z q (Icc 0 T) :=
    F.segment_unique hz (fun t _ => hq t) (by simp [q,hs])
  have hp : Function.Periodic q T := by
    have hi : q (0+T) = q 0 := by
      rw [zero_add,←he (right_mem_Icc.mpr hT.le),←he (left_mem_Icc.mpr hT.le),hcl]
    exact congrFun ((hq.shift T).unique hq hi)
  obtain ⟨w,hw⟩ := hv
  obtain ⟨u,hu,hval⟩ := hp.exists_mem_Ioc hT (w-s) 0
  rw [zero_add] at hu
  have hh : z u = v := by rw [he (Ioc_subset_Icc_self hu),←hval];simpa [q] using hw
  exact ⟨u,⟨hu.1,hu.2.lt_of_ne (fun h => hne (hh.symm.trans (h ▸ hcl)))⟩,hh⟩

private theorem closed_inward {f : Plane → Plane} {τ : ℝ → ℝ} {a : ℝ → Plane}
    (hp : p.saddleRange) (hq : 0 < p.q) (hg : ∀ y > 0, 0 < g.eval y)
    (ht : 0 < τ c) (ht' : DifferentiableAt ℝ τ c)
    (R : Cross (g.shift p c) (a c) x) (hn : 1 < deriv (rayReturn (g.shift p c).field (a c)) x)
    (hno : ∀ t ∈ Ioo 0 (τ c), f (c,t) ≠ launch (a c) x)
    (ha : f (c,0) = launch (a c) x)
    (heq : ∀ᶠ u in 𝓝 c, f (u,τ u) = f (u,0))
    (hsmooth : ∀ t ∈ Icc 0 (τ c), AnalyticAt ℝ f (c,t))
    (hode : ∀ t ∈ Icc 0 (τ c), ∀ᶠ w in 𝓝 (c,t),
      HasDerivAt (fun s => f (w.1,s)) ((g.shift p w.1).field.eval (f w)) w.2)
    {l n : ℝ} (hln : l < n) (hv' : n = R.speed hp) :
    ∀ᶠ s in 𝓝[>] c, ∃ t ∈ Ioo 0 (τ c), (f (s,t)).2 = p.A ∧
      (f (s,t)).1 ∈ Ioo (entry p n).1 (entry p l).1 := by
  have hc (t : ℝ) (h : t ∈ Icc 0 (τ c)) : ContDiffAt ℝ 2 f (c,t) := (hsmooth t h).contDiffAt
  let F := (g.shift p c).field
  let z := fun t => f (c,t)
  let ξ := fun t => fderiv ℝ f (c,t) (1,0)
  let V := F.eval (launch (a c) x)
  have h₀ : 0 ∈ Icc 0 (τ c) := ⟨le_rfl,ht.le⟩
  have h₁ : τ c ∈ Icc 0 (τ c) := ⟨ht.le,le_rfl⟩
  have z₀ : z 0 = launch (a c) x := ha
  have z₁ : z (τ c) = launch (a c) x := heq.self_of_nhds.trans ha
  have dz (t : ℝ) (h : t ∈ Icc 0 (τ c)) : HasDerivAt z (F.eval (z t)) t :=
    (hode t h).self_of_nhds
  have dξ (t : ℝ) (h : t ∈ Icc 0 (τ c)) :
      HasDerivAt ξ (Retention.jac F (z t) (ξ t) + (g.eval (z t).2,0)) t :=
    column (hc t h) (hode t h)
  have hv := R.visit.up
  have ξ₁ : ξ (τ c) + deriv τ c • V = ξ 0 := by
    have h := (hsmooth _ h₁).differentiableAt.hasFDerivAt
    have h' := h.comp_hasDerivAt c ((hasDerivAt_id c).prodMk ht'.hasDerivAt)
    have h'' := (hsmooth _ h₀).differentiableAt.hasFDerivAt.comp_hasDerivAt c
      ((hasDerivAt_id c).prodMk (hasDerivAt_const c (0:ℝ)))
    have heq := h'.unique (h''.congr_of_eventuallyEq heq)
    have ht₁ := h.comp_hasDerivAt (τ c) ((hasDerivAt_const (τ c) c).prodMk (hasDerivAt_id (τ c)))
    have he : fderiv ℝ f (c,τ c) (0,1) = V := (ht₁.unique (dz _ h₁)).trans (congrArg _ z₁)
    rw [show (1,deriv τ c) = ((1,0):Plane) + deriv τ c • ((0,1):Plane) by simp,
      map_add,map_smul,he] at heq
    exact heq
  let b := fun t => F.trace (z t)
  let w := fun t => Real.exp (-(∫ s in 0..t, b s))
  have hcont (t : ℝ) (h : t ∈ Icc 0 (τ c)) : ∀ᶠ s in 𝓝 t, ContinuousAt b s := by
    have htr : Continuous F.trace := by unfold Field.trace Poly.dx Poly.dy; fun_prop
    have hx' : ContinuousAt (fun u => (c,u)) t := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hx'.eventually ((hc _ h).eventually (by simp))] with s hs
    exact htr.continuousAt.comp (hs.continuousAt.comp_of_eq (continuousAt_const.prodMk continuousAt_id) rfl)
  have dw (t : ℝ) (h : t ∈ Icc 0 (τ c)) : HasDerivAt w (w t * -b t) t := by
    have h' := hcont t h
    obtain ⟨l,r,ht₁,hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp h'
    have hm := ContinuousAt.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo (fun s hs => hu hs) t ht₁
    have hi : ContinuousOn b (uIcc 0 t) := by
      rw [uIcc_of_le h.1]
      exact fun s hs => (hcont s ⟨hs.1,hs.2.trans h.2⟩).self_of_nhds.continuousWithinAt
    exact (intervalIntegral.integral_hasDerivAt_right hi.intervalIntegrable hm h'.self_of_nhds).neg.exp
  have bv : wedge (deriv (launch (a c)) x) (F.eval (launch (a c) x)) ≠ 0 := by
    rw [(launch_deriv (a c) x).deriv]
    simpa [wedge] using hv.ne'
  have hm := (Return.section_multiplier (n := 1) le_rfl ⟨R.ray.pos,lt_add_one x⟩ ht
    ((launch_analytic (a c)).of_le le_top).contDiffAt (R.ray.regular R.zero).1.continuousAt R.fix bv
    (R.visit.near.mono fun _ h => h.2) z₀ z₁ hno dz).2
  have wT : w (τ c) < 1 := by
    unfold w
    rw [Real.exp_neg,←hm]
    exact inv_lt_one_of_one_lt₀ hn
  have w₀ : w 0 = 1 := by simp [w]
  have hy (t : ℝ) (h : t ∈ Icc 0 (τ c)) : 0 < (z t).2 :=
    R.upper ((R.L.arc_iff dz h).mpr (z₀.symm ▸ R.launch_mem))
  let u : Variation.Trajectory (g.shift p c) :=
    ⟨τ c,ht,z,w,z₁.trans z₀.symm,dz,hy,w₀,fun t h => (dw t h).congr_deriv (mul_comm _ _),
      fun _ _ => Real.exp_pos _⟩
  have hwe : wedge (F.eval (z (τ c))) (ξ (τ c)) = wedge (F.eval (z 0)) (ξ 0) := by
    rw [z₁,z₀,show ξ (τ c) = ξ 0-deriv τ c • V from eq_sub_of_add_eq ξ₁]
    dsimp [wedge,V]
    ring
  have H := corrected_wedge u ⟨hp.1,hq⟩ hg (by change 0 < (F.eval (z 0)).2;rw [z₀];exact hv)
    wT dξ hwe
  have hentry : entry p n ∈ range R.L.z := by rw [hv']; exact R.speed_mem hp
  have hdown : (F.eval (entry p n)).2 < 0 :=
    entry_down (p:=g.shift p c) hp (hv'.symm ▸ R.speed_pos hp)
  have hne : entry p n ≠ z 0 := by
    intro he
    rw [he,z₀] at hdown
    exact hdown.not_gt hv
  obtain ⟨t,ht0,he⟩ := descending_hit ht dz (z₁.trans z₀.symm) R.L
    (z₀.symm ▸ R.launch_mem) hentry hne
  have hit := Ioo_subset_Icc_self ht0
  have hpos := H t hit
  change 0 < wedge (F.eval (z t)) (ξ t)+g.primitive (g.shift p c) (z t).2 at hpos
  have hheight : (z t).2 = p.A := he ▸ rfl
  simp only [hheight,Drive.primitive,Drive.shifted_A,intervalIntegral.integral_same,mul_zero,add_zero] at hpos
  rw [←he] at hdown
  have hys : HasDerivAt (fun t => (z t).2) (F.eval (z t)).2 t := (dz t hit).snd
  obtain ⟨d,hd,hdan,hde,_⟩ := event (f:=Prod.snd ∘ f) (analyticAt_snd.comp (hsmooth t hit))
    (hys.deriv.trans_ne hdown.ne)
  let X := fun s => f (s,d s)
  have X₀ : X c = z t := by unfold X;rw [hd]
  have Xeq : ∀ᶠ s in 𝓝 c, (X s).2 = p.A := hde.mono fun _ h => h.trans hheight
  have dX : HasDerivAt X (ξ t + deriv d c • F.eval (z t)) c := by
    have h := (hsmooth _ hit).differentiableAt.hasFDerivAt
    have ht₁ := h.comp_hasDerivAt t ((hasDerivAt_const t c).prodMk (hasDerivAt_id t))
    have heq : fderiv ℝ f (c,t) (0,1) = F.eval (z t) := ht₁.unique (dz t hit)
    have hh := h.comp_hasDerivAt_of_eq c
      ((hasDerivAt_id c).prodMk hdan.differentiableAt.hasDerivAt) (by simp [hd])
    rw [show (1,deriv d c) = ((1,0):Plane) + deriv d c • ((0,1):Plane) by simp,
      map_add,map_smul,heq] at hh
    exact hh
  have hv₁ : HasDerivAt (fun s => (X s).1) (ξ t + deriv d c • F.eval (z t)).1 c := dX.fst
  have hv₂ : HasDerivAt (fun s => (X s).2) (ξ t + deriv d c • F.eval (z t)).2 c := dX.snd
  have hz : (ξ t + deriv d c • F.eval (z t)).2 = 0 :=
    hv₂.unique ((hasDerivAt_const c p.A).congr_of_eventuallyEq Xeq)
  have hx : 0 < (ξ t + deriv d c • F.eval (z t)).1 := by
    have hw : 0 < wedge (F.eval (z t)) (ξ t + deriv d c • F.eval (z t)) := by
      convert hpos using 1
      dsimp [wedge]
      ring
    unfold wedge at hw
    rw [hz,mul_zero,zero_sub] at hw
    exact pos_of_mul_neg_right (neg_pos.mp hw) hdown.le
  let d₀ := (entry p n).1
  have hi := pos_right (f:=fun s => (X s).1-d₀) (x:=c)
    (by rw [X₀,he,sub_self]) ((hv₁.sub_const d₀).deriv.symm ▸ hx)
  have ho := hv₁.continuousAt.eventually_mem
    (Iio_mem_nhds (show (X c).1 < (entry p l).1 by rw [X₀,he];exact entry_anti hp hln))
  have hi' := hdan.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (hd.symm ▸ ht0))
  filter_upwards [hi,ho.filter_mono nhdsWithin_le_nhds,hi'.filter_mono nhdsWithin_le_nhds,
    Xeq.filter_mono nhdsWithin_le_nhds] with s hi ho hi' he
  exact ⟨d s,hi',he,sub_pos.mp hi,ho⟩

private theorem inward_branch (hp : p.saddleRange) (hq : 0 < p.q)
    (hg₀ : ∀ y > 0, 0 < g.eval y)
    {a : ℝ → Plane} {r : ℝ → ℝ} (ha : AnalyticAt ℝ a c) (hr : AnalyticAt ℝ r c)
    (R : Cross (g.shift p c) (a c) (r c)) (hn : 1 < deriv (rayReturn (g.shift p c).field (a c)) (r c))
    (hret : ∀ᶠ s in 𝓝 c, Cross (g.shift p s) (a s) (r s))
    {l n : ℝ} (hl : 0 < l) (hln : l < n) (hv : n = R.speed hp) :
    ∀ᶠ s in 𝓝[>] c, ∀ v : Cross (g.shift p s) (a s) (r s), v.speed hp ∈ Ioo l n := by
  obtain ⟨T,hT,z,H,h₀,_,hno,hf⟩ := R.ray.chart R.zero
  let d := fun t => g.data p a (t,r t)
  let E := Confinement.enter ∘ d
  let τ := H.time ∘ E
  let f := fun w : Plane => a w.1 + H.flow (E w.1,w.2)
  have e₀ : E c = (Flow.coefficients ((g.shift p c).field.about (a c)),z 0) := by
    simp [E,d,Drive.data,Confinement.enter,Confinement.aboutCoeff,h₀]
  have ht₀ : τ c = T := by simp only [τ,Function.comp_apply,e₀,H.time_eq]
  have dD : AnalyticAt ℝ d c :=
    (g.analytic_data p ha).comp (f:=fun t => (t,r t)) (x:=c) (analyticAt_id.prod hr)
  have dE : AnalyticAt ℝ E c := Confinement.enter_smooth.contDiffAt.analyticAt.comp dD
  have ht := H.analytic_time
  have hg := H.regular
  rw [←e₀] at hg ht
  have dg := dE.continuousAt.eventually hg
  have dt : DifferentiableAt ℝ τ c := (ht.comp dE).differentiableAt
  have sub : Icc 0 (τ c) ⊆ Ioo (-H.δ) (T+H.δ) := by
    rw [ht₀]
    exact fun t h => ⟨by linarith [h.1,H.pos],by linarith [h.2,H.pos]⟩
  have early (t : ℝ) (ht : t ∈ Ioo 0 (τ c)) : f (c,t) ≠ launch (a c) (r c) := by
    intro he
    rw [ht₀] at ht
    have hz := H.agrees t (Ioo_subset_Icc_self ht)
    rw [←e₀] at hz
    exact hno _ ht (hz ▸ (add_left_cancel he).symm ▸
      (show (r c,(0:ℝ)) ∈ Rotation.ray from ⟨R.ray.pos,rfl⟩))
  have first : ∀ᶠ t in 𝓝 c, f (t,0) = launch (a t) (r t) := by
    filter_upwards [dg] with t h
    exact congrArg (a t + ·) h.1
  have last : ∀ᶠ t in 𝓝 c, f (t,τ t) = f (t,0) := by
    have hed : ((Flow.coefficients (g.shift p c).field,a c),r c) = d c := rfl
    rw [hed] at hf
    filter_upwards [dD.continuousAt.eventually hf,first,hret] with t ht hi hv
    have heq : H.flow (E t,τ t) = (rayReturn (g.shift p t).field (a t) (r t),0) := by
      simpa only [d,Drive.data,Flow.field_coefficients,E,τ,Function.comp_apply] using ht.2
    rw [hi]
    simp [f,heq,launch,hv.fix]
  have smooth (t : ℝ) (h : t ∈ Icc 0 (τ c)) : AnalyticAt ℝ f (c,t) := by
    have hu : ContDiffAt ℝ ω (fun v : Plane => (E v.1,v.2)) (c,t) :=
      (dE.contDiffAt.comp (c,t) contDiffAt_fst).prodMk contDiffAt_snd
    exact ((ha.contDiffAt.comp (c,t) contDiffAt_fst).add
      ((hg.self_of_nhds.2 t (sub h)).1.contDiffAt.comp (c,t) hu)).analyticAt
  have sol : ∀ᶠ u in 𝓝 c, ∀ t ∈ Ioo (-H.δ) (T+H.δ),
      HasDerivAt (fun s => f (u,s)) ((g.shift p u).field.eval (f (u,t))) t := by
    filter_upwards [dg] with u hu
    intro t ht
    have hv := (hu.2 _ ht).2
    change HasDerivAt _ (((g.shift p u).field.about (a u)).eval (H.flow (E u,t))) t at hv
    rw [Field.eval_about] at hv
    exact hv.const_add (a u)
  have ode (t : ℝ) (h : t ∈ Icc 0 (τ c)) : ∀ᶠ w in 𝓝 (c,t),
      HasDerivAt (fun s => f (w.1,s)) ((g.shift p w.1).field.eval (f w)) w.2 := by
    filter_upwards [prod_mem_nhds sol (isOpen_Ioo.mem_nhds (sub h))] with w hw
    exact hw.1 _ hw.2
  have h := closed_inward hp hq hg₀ (ht₀.symm ▸ hT) dt R hn early first.self_of_nhds last smooth ode hln hv
  filter_upwards [h,first.filter_mono nhdsWithin_le_nhds,sol.filter_mono nhdsWithin_le_nhds] with s h h₀ sol
  intro v
  obtain ⟨t,ht,hy,hx⟩ := h
  have hm : f (s,t) ∈ range v.L.z := (v.L.arc_iff (fun t ht => sol t (sub ht))
    (Ioo_subset_Icc_self ht)).mpr (h₀.symm ▸ v.launch_mem)
  have hd : ((g.shift p s).field.eval (f (s,t))).2 < 0 := by
    have hd := entry_down hp hl
    rw [Params.field_eval] at hd ⊢
    change (f (s,t)).1 * (f (s,t)).2 + p.A/(1+2*p.q) < 0
    rw [hy]
    exact lt_trans (add_lt_add_left (mul_lt_mul_of_pos_right hx.2 hp.1) _) hd
  have he := same_entry v.L hp hm hy hd (v.speed_pos hp) (v.speed_mem hp)
  rw [he,entry_shift] at hx
  exact ⟨(entry_anti hp).lt_iff_gt.mp hx.2,(entry_anti hp).lt_iff_gt.mp hx.1⟩

private theorem rising_near {f : Plane → ℝ} {v : ℝ → ℝ}
    (ha : AnalyticAt ℝ f (c,v c)) (hv : ContinuousAt v c) (hd : 0 < deriv (fun s => f (c,s)) (v c)) :
    ∀ᶠ t in 𝓝 c, 0 < deriv (fun s => f (t,s)) (v t) := by
  have he (t : ℝ) (h : AnalyticAt ℝ f (t,v t)) :
      deriv (fun s => f (t,s)) (v t) = fderiv ℝ f (t,v t) (0,1) :=
    (h.differentiableAt.hasFDerivAt.comp_hasDerivAt (v t)
      ((hasDerivAt_const (v t) t).prodMk (hasDerivAt_id (v t)))).deriv
  rw [he c ha] at hd
  have hn : ContinuousAt (fun z => fderiv ℝ f z (0,1)) (c,v c) :=
    ha.fderiv.continuousAt.clm_apply continuousAt_const
  have hpair : ContinuousAt (fun t => (t,v t)) c := continuousAt_id.prodMk hv
  filter_upwards [hpair.eventually ha.eventually_analyticAt,
    hpair.eventually (hn.eventually_mem (Ioi_mem_nhds hd))] with t h h'
  exact (he t h).symm ▸ h'

/-- A strict repeller at the upper end of a descending launch band
continues to the interior of that band when the parameter increases. -/
theorem advances_right {m : Plane} {l n : ℝ} (hp : p.saddleRange) (hq : 0 < p.q)
    (hg : ∀ y > 0, 0 < g.eval y) (hdet : 0 < (g.shift p c).field.det m)
    (R : Cross (g.shift p c) m x) (hn : 1 < deriv (rayReturn (g.shift p c).field m) x)
    (hl : 0 < l) (hln : l < n) (hv : n = R.speed hp) :
    ∀ᶠ t in 𝓝[>] c, Between (g.shift p t) hp true l n := by
  obtain ⟨a,rfl,ha,he⟩ := g.analytic_mark p hp R.pos R.zero hdet
  have hg' := g.regular p ha R
  have dh : 0 < deriv (fun s => g.gap p a (c,s)) x := by
    change 0 < deriv (delta (g.shift p c).field (a c)) x
    rw [delta_eq R.ray R.zero]
    exact sub_pos.mpr hn
  obtain ⟨v,hv',hva,hve,_⟩ := event hg'.1 dh.ne'
  subst x
  have hpair : ContinuousAt (fun t => (t,v t)) c := continuousAt_id.prodMk hva.continuousAt
  have hret : ∀ᶠ t in 𝓝 c, Cross (g.shift p t) (a t) (v t) := by
    have hpos := ha.continuousAt.snd.eventually_mem (Ioi_mem_nhds R.pos)
    filter_upwards [he,hpos,hpair.eventually hg'.2,hve] with t ht hpos hr heq
    have hzin : g.gap p a (c,v c) = 0 := sub_eq_zero.mpr R.fix
    exact ⟨ht,hpos,hr,sub_eq_zero.mp (heq.trans hzin)⟩
  have hd := rising_near hg'.1 hva.continuousAt dh
  have hi := inward_branch hp hq hg ha hva R hn hret hl hln hv
  filter_upwards [hi,hret.filter_mono nhdsWithin_le_nhds,hd.filter_mono nhdsWithin_le_nhds] with t hi hret hd
  exact ⟨a t,v t,hret,hd.le,hi hret⟩

open FourCycles.One

private theorem band_empty {b : Positive.Profile} (h : Positive.Represents p b) (hd : b.d < 0)
    (w : Path p g) (s v : Saddle.Flights p) {j : ℝ} (hj : j ∈ Ioo 0 1)
    (hi : Between (g.shift p j) (w.range j) (rising p) (s.i.p.speed 0) (v.i.p.speed 0)) :
    False := by
  have hn (t : ℝ) (ht : t ∈ Ico 0 1) : One.Stable.Neutral (g.shift p t) := by
    obtain ⟨b,hb,hd⟩ := w.profile ht
    exact One.Stable.opposite_neutral hb hd
  have H := Conditions.of_match h hd s
  let U := s.i.p.speed 0
  let V := v.i.p.speed 0
  let R := w.occupied (rising p) U V
  have hmem {t : ℝ} (ht : t ∈ Icc 0 1) (hc : Between (g.shift p t) (w.range t) (rising p) U V) :
      t ∈ R := by
    obtain ⟨m,r,a,hd,hs⟩ := hc
    exact ⟨ht,m,r,a,hd,Ioo_subset_Icc_self hs⟩
  have hi' := hmem (Ioo_subset_Icc_self hj) hi
  have hc : IsCompact R := w.compact h s H s.i.p_pos
  obtain ⟨t,ht,hmax⟩ := hc.exists_isMaxOn ⟨_,hi'⟩ continuous_id.continuousOn
  have hpos := hj.1.trans_le (hmax hi')
  obtain ⟨ht,m,r,a,hd,hs⟩ := ht
  have hb : Between (g.shift p t) (w.range t) (rising p) U V := by
    have hv (d : Saddle.Flights p) := g.distinct w.H hpos w.S d (a.flights (w.range t))
    exact ⟨m,r,a,hd,hs.1.lt_of_ne (hv s).symm,hs.2.lt_of_ne (hv v)⟩
  have ht' : t ∈ Ico 0 1 := ⟨ht.1,ht.2.lt_of_ne (by
    intro e;subst t;exact w.terminal_empty hb)⟩
  obtain ⟨k,hk,ho⟩ := w.advances h s H ht' (hn t ht') s.i.p_pos hb
  exact hk.1.not_ge (hmax (hmem ⟨ht.1.trans hk.1.le,hk.2.le⟩ ho))

private theorem profile_path {b : Positive.Profile} (h : Positive.Represents p b)
    (hd : b.d < 0) (s : Saddle.Flights p) : ∃ g, Path p g := by
  obtain ⟨ha,hP,hJ,_⟩ := sink_occupation h hd s
  have hcut : 1 < b.cutoff^2 := by
    have hk : 0 < b.k := sub_pos.mpr b.q_lt
    unfold Positive.Profile.cutoff
    have hv := div_pos hk b.q_pos
    nlinarith
  exact path_exists h hd (hcut.trans (ha.trans (hP.trans hJ)))

/-- An ordered triple with a nonrepelling middle and a strictly repelling
outer member is impossible for an opposite-root upper sink. -/
theorem no_triple {b : Positive.Profile} (h : Positive.Represents p b) (hd : b.d < 0)
    {m : Plane} {r₁ r₂ r₃ : ℝ} (h₁ : Cross p m r₁) (h₂ : Cross p m r₂) (h₃ : Cross p m r₃)
    (h₁₂ : r₁ < r₂) (h₂₃ : r₂ < r₃)
    (hm : deriv (rayReturn p.field m) r₂ ≤ 1) (ho : 1 < deriv (rayReturn p.field m) r₃) :
    False := by
  have H := p.saddleRange_of_positive (h.A ▸ b.A_pos) (h.q ▸ b.q_pos) (h.q ▸ b.q_lt)
  let s := h₁.flights H
  let v := h₃.flights H
  obtain ⟨g,w⟩ := profile_path h hd s
  have H₀ := Conditions.of_match h hd s
  have h₀ : (0:ℝ) ∈ Ico 0 1 := ⟨le_rfl,zero_lt_one⟩
  let l := s.i.p.speed 0
  let n := v.i.p.speed 0
  by_cases hq : p.q ≤ 1/3
  · have heq : rising p = true := by simp only [rising,hq,decide_true]
    have a : Cross (g.shift p 0) m r₃ := by simpa only [Drive.zero] using h₃
    have hdet := (w.mark_bounds h s H₀ (Ico_subset_Icc_self h₀) a.pos.le a.zero).2.1
    have hln : l < n := h₁.speed_lt H h₃ (h₁₂.trans h₂₃)
    have hn : n = a.speed (w.range 0) := by
      change h₃.speed H = _
      simp only [Drive.zero]
    have hd' : 1 < deriv (rayReturn (g.shift p 0).field m) r₃ := by simpa only [Drive.zero] using ho
    have hnear := advances_right H w.q w.S hdet a hd' s.i.p_pos hln hn
    have hright : ∀ᶠ j in 𝓝[>] (0:ℝ), j ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
    obtain ⟨j,hj,hi⟩ := (hright.and hnear).exists
    rw [←heq] at hi
    exact band_empty h hd w s v hj hi
  have heq : rising p = false := by simp only [rising,hq,decide_false]
  have hgood : Good (rising p) (delta p.field m) r₂ := by
    rw [Good,heq,delta_eq h₂.ray h₂.zero]
    exact sub_nonpos.mpr hm
  have init : Between p H (rising p) l n :=
    ⟨m,r₂,h₂,hgood,h₁.speed_lt H h₂ h₁₂,h₂.speed_lt H h₃ h₂₃⟩
  have init' : Between (g.shift p 0) (w.range 0) (rising p) l n := by
    simpa only [Drive.zero] using init
  have hc : One.Stable.Neutral (g.shift p 0) := by
    simpa only [Drive.zero] using One.Stable.opposite_neutral h hd
  obtain ⟨j,hj,hi⟩ := w.advances h s H₀ h₀ hc s.i.p_pos init'
  exact band_empty h hd w s v hj hi

private theorem between_forbidden {b : Positive.Profile} (h : Positive.Represents p b) (hd : b.d < 0)
    {m : Plane} {l u v : ℝ} (a : Cross p m l) (c : Cross p m u) (d : Cross p m v)
    (hl : l < u) (hu : u < v) (hc : Good (rising p) (delta p.field m) u) :
    False := by
  have H := p.saddleRange_of_positive (h.A ▸ b.A_pos) (h.q ▸ b.q_pos) (h.q ▸ b.q_lt)
  let s := a.flights H
  let t := d.flights H
  obtain ⟨g,w⟩ := profile_path h hd s
  have H₀ := Conditions.of_match h hd s
  have h₀ : (0:ℝ) ∈ Ico 0 1 := ⟨le_rfl,zero_lt_one⟩
  have init : Between p H (rising p) (s.i.p.speed 0) (t.i.p.speed 0) :=
    ⟨m,u,c,hc,a.speed_lt H c hl,c.speed_lt H d hu⟩
  have init' : Between (g.shift p 0) (w.range 0) (rising p) (s.i.p.speed 0) (t.i.p.speed 0) := by
    simpa only [Drive.zero] using init
  have hneut : One.Stable.Neutral (g.shift p 0) := by
    simpa only [Drive.zero] using One.Stable.opposite_neutral h hd
  obtain ⟨j,hj,hi⟩ := w.advances h s H₀ h₀ hneut s.i.p_pos init'
  exact band_empty h hd w s t hj hi

private theorem good_between {m : Plane} {l u : ℝ} (a : Cross p m l) (c : Cross p m u)
    (hl : l < u) (up : Bool) : ∃ v ∈ Icc l u, Cross p m v ∧ Good up (delta p.field m) v := by
  have h := disk_return c.periodic c.surrounds c.zero (horiz p) c.ray.pos c.launch_mem
  have hr (r : ℝ) (h' : r ∈ Icc l u) : HasRay p.field m r :=
    h r ⟨a.ray.pos.trans_le h'.1,h'.2⟩
  have ha (r : ℝ) (h' : r ∈ Icc l u) : AnalyticAt ℝ (delta p.field m) r :=
    ((hr r h').regular c.zero).1.sub analyticAt_id
  obtain ⟨r,hx,he,hh⟩ := find_cross up hl ha (by simp [delta,a.fix,c.fix])
  exact ⟨r,hx,⟨c.zero,c.pos,hr r hx,sub_eq_zero.mp he⟩,hh⟩

private theorem no_four {b : Positive.Profile} (h : Positive.Represents p b) (hd : b.d < 0)
    {m : Plane} {l u v k : ℝ} (a : Cross p m l) (c : Cross p m u)
    (d : Cross p m v) (e : Cross p m k) (hl : l < u) (hu : u < v) (hv : v < k) :
    False := by
  obtain ⟨r,hr,hm,hc⟩ := good_between c d hu (rising p)
  exact between_forbidden h hd a hm e (hl.trans_le hr.1) (hr.2.trans_lt hv) hc

private theorem simple_ends {b : Positive.Profile} (h : Positive.Represents p b) (hd : b.d < 0)
    {m : Plane} (hs : p.field.attractingFocus m) {l u v : ℝ}
    (a : Cross p m l) (c : Cross p m u) (d : Cross p m v) (hl : l < u) (hu : u < v)
    (hna : deriv (rayReturn p.field m) l ≠ 1) (hnd : deriv (rayReturn p.field m) v ≠ 1) :
    False := by
  by_cases hq : rising p = true
  · rcases lt_or_gt_of_ne hnd with hn|hn
    · obtain ⟨r,hr,hm,hc⟩ := good_between c d hu (rising p)
      have hlt : r < v := hr.2.lt_of_ne (by
        intro he
        rw [Good,hq,he,delta_eq d.ray d.zero] at hc
        exact hn.not_ge (sub_nonneg.mp hc))
      exact between_forbidden h hd a hm d (hl.trans_le hr.1) hlt hc
    rcases le_or_gt (deriv (rayReturn p.field m) u) 1 with hm|hm
    · exact no_triple h hd a c d hl hu hm hn
    apply between_forbidden h hd a c d hl hu
    rw [Good,hq,delta_eq c.ray c.zero]
    exact sub_nonneg.mpr hm.le
  have heq : rising p = false := Bool.eq_false_iff.mpr hq
  rcases lt_or_gt_of_ne hna with hn|hn
  · have hr := disk_return a.periodic a.surrounds a.zero (horiz p) a.ray.pos a.launch_mem
    obtain ⟨t,ht,ht'⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 l from Ioo_mem_nhdsGT a.ray.pos).and
      ((sink_sign hs).filter_mono nhdsWithin_le_nhds)).exists
    have hdiff (x : ℝ) (hx : x ∈ Icc t l) : DifferentiableAt ℝ (delta p.field m) x :=
      ((hr x ⟨ht.1.trans_le hx.1,hx.2⟩).regular a.zero).1.differentiableAt.sub differentiableAt_id
    obtain ⟨x,hx,hz,hgo⟩ := ascending_zero ht.2 hdiff (ht' (hr t ⟨ht.1,ht.2.le⟩)).le
      (le_of_eq (sub_eq_zero.mpr a.fix).symm)
    have hlt : x < l := hx.2.lt_of_ne (by
      intro he
      rw [he,delta_eq a.ray a.zero] at hgo
      exact hn.not_ge (sub_nonneg.mp hgo))
    let z : Cross p m x := ⟨a.zero,a.pos,hr x ⟨ht.1.trans_le hx.1,hx.2⟩,sub_eq_zero.mp hz⟩
    exact no_four h hd z a c d hlt hl hu
  obtain ⟨r,hr,hm,hc⟩ := good_between a c hl (rising p)
  have hlt : l < r := hr.1.lt_of_ne (by
    intro he
    rw [Good,heq,←he,delta_eq a.ray a.zero] at hc
    exact hn.not_ge (sub_nonpos.mp hc))
  exact between_forbidden h hd a hm d hlt (hr.2.trans_lt hu) hc

private theorem gap_derivs {P : ℝ → ℝ} (h : AnalyticAt ℝ P x) :
    deriv (P-id) x = deriv P x - 1 ∧ deriv (deriv (P-id)) x = iteratedDeriv 2 P x := by
  have he : deriv (P-id) =ᶠ[𝓝 x] fun y => deriv P y - 1 := by
    filter_upwards [h.eventually_analyticAt] with y hy
    exact (hy.differentiableAt.hasDerivAt.sub (hasDerivAt_id _)).deriv
  refine ⟨he.eq_of_nhds,?_⟩
  rw [he.deriv_eq,(h.deriv.differentiableAt.hasDerivAt.sub_const 1).deriv,
    iteratedDeriv_succ (n := 1),iteratedDeriv_one]

private theorem left_negative {f : ℝ → ℝ} (hf : AnalyticAt ℝ f x) (hz : f x = 0)
    (hd : 0 ≤ deriv f x) (hdd : deriv f x = 0 → deriv (deriv f) x < 0) :
    ∀ᶠ s in 𝓝[<] x, f s < 0 := by
  have h : ∀ᶠ y in 𝓝 x, y < x → 0 < deriv f y := by
    rcases hd.eq_or_lt with hn | hn
    · filter_upwards [eventually_nhdsWithin_sign_eq_of_deriv_neg (hdd hn.symm) hn.symm]
        with y hy hxy
      exact sign_eq_one_iff.mp (hy.trans (sign_pos (sub_pos.mpr hxy)))
    filter_upwards [hf.deriv.continuousAt.eventually_mem (Ioi_mem_nhds hn)] with y hy _
    exact hy
  obtain ⟨l,r,hx,hr⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h.and hf.eventually_analyticAt)
  filter_upwards [Ioo_mem_nhdsLT hx.1] with s hs
  have sub : Icc s x ⊆ Ioo l r := fun _ hy => ⟨hs.1.trans_le hy.1,hy.2.trans_lt hx.2⟩
  have mono : StrictMonoOn f (Icc s x) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun y hy => (hr (sub hy)).2.continuousAt.continuousWithinAt)
    rw [interior_Icc]
    exact fun y hy => (hr (sub (Ioo_subset_Icc_self hy))).1 hy.2
  exact (mono (left_mem_Icc.mpr hs.2.le) (right_mem_Icc.mpr hs.2.le) hs.2).trans_eq hz


private theorem right_negative {f : ℝ → ℝ} (hf : AnalyticAt ℝ f x) (hz : f x = 0)
    (hd : deriv f x ≤ 0) (hdd : deriv f x = 0 → deriv (deriv f) x < 0) :
    ∀ᶠ s in 𝓝[>] x, f s < 0 := by
  have h : ∀ᶠ y in 𝓝 x, x < y → deriv f y < 0 := by
    rcases hd.eq_or_lt with hn | hn
    · filter_upwards [eventually_nhdsWithin_sign_eq_of_deriv_neg (hdd hn) hn]
        with y hy hxy
      exact sign_eq_neg_one_iff.mp (hy.trans (sign_neg (sub_neg.mpr hxy)))
    filter_upwards [hf.deriv.continuousAt.eventually_mem (Iio_mem_nhds hn)] with y hy _
    exact hy
  obtain ⟨l,r,hx,hr⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h.and hf.eventually_analyticAt)
  filter_upwards [Ioo_mem_nhdsGT hx.2] with s hs
  have sub : Icc x s ⊆ Ioo l r := fun _ hy => ⟨hx.1.trans_le hy.1,hy.2.trans_lt hs.2⟩
  have mono : StrictAntiOn f (Icc x s) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun y hy => (hr (sub hy)).2.continuousAt.continuousWithinAt)
    rw [interior_Icc]
    exact fun y hy => (hr (sub (Ioo_subset_Icc_self hy))).1 hy.1
  exact (mono (left_mem_Icc.mpr hs.1.le) (right_mem_Icc.mpr hs.1.le) hs.1).trans_eq hz


theorem three_hits {m : Plane} {x y z : ℝ} (a : Cross p m x) (b : Cross p m y) (c : Cross p m z)
    (ha : SimpleRoot (delta p.field m) x) (hb : SimpleRoot (delta p.field m) y)
    (hc : SimpleRoot (delta p.field m) z) (hxy : x < y) (hyz : y < z) :
    3 ≤ (p.field.nest m).encard := by
  have ht : ({x,y,z}: Set ℝ).encard = 3 :=
    Set.encard_eq_three.mpr ⟨x,y,z,hxy.ne,(hxy.trans hyz).ne,hyz.ne,rfl⟩
  apply le_trans _ (encard_mono (show p.field.hyperbolicNest m ⊆ p.field.nest m from fun _ h => h.1))
  rw [←ht]
  apply simple_rays_count (enclosed_good a.surrounds a.zero) (horiz p)
  intro t ht
  simp only [mem_insert_iff,mem_singleton_iff] at ht
  rcases ht with rfl|rfl|rfl
  · exact ⟨a.ray,ha⟩
  · exact ⟨b.ray,hb⟩
  exact ⟨c.ray,hc⟩

private theorem split_signed {a : ℝ → Plane} {l n : ℝ}
    (f : Filter ℝ) (hf' : f ≤ 𝓝 c) (k : ℝ) (hk : k=1 ∨ k= -1) (ha : AnalyticAt ℝ a c)
    (he : ∀ᶠ t in 𝓝 c, (g.shift p t).field.eval (a t) = 0)
    (R : Cross (g.shift p c) (a c) x)
    (hn : deriv (rayReturn (g.shift p c).field (a c)) x = 1 →
      k*iteratedDeriv 2 (rayReturn (g.shift p c).field (a c)) x < 0 ∧
      ∀ᶠ t in f, 0 < k*g.gap p a (t,x))
    (hx : x ∈ Ioo l n) :
    ∀ᶠ t in f, ∃ u v, u ∈ Ioo l n ∧ v ∈ Ioo l n ∧
      Cross (g.shift p t) (a t) u ∧ Cross (g.shift p t) (a t) v ∧
      SimpleRoot (delta (g.shift p t).field (a t)) u ∧ SimpleRoot (delta (g.shift p t).field (a t)) v ∧
      (deriv (rayReturn (g.shift p c).field (a c)) x = 1 → u < v) := by
  obtain ⟨hc,hf⟩ := g.regular p ha R
  have hpos := ha.continuousAt.snd.eventually_mem (Ioi_mem_nhds R.pos)
  let D := fun t x => g.gap p a (t,x)
  have h₀ : D c x = 0 := sub_eq_zero.mpr R.fix
  have hD : AnalyticAt ℝ (D c) x :=
    hc.comp (f:=fun u => (c,u)) (analyticAt_const.prod analyticAt_id)
  obtain ⟨d₁,d₂⟩ := gap_derivs (R.ray.regular R.zero).1
  change deriv (D c) x = _ at d₁
  change deriv (deriv (D c)) x = _ at d₂
  by_cases hN : deriv (rayReturn (g.shift p c).field (a c)) x = 1
  swap
  · have hd : deriv (D c) x ≠ 0 := d₁.trans_ne (sub_ne_zero.mpr hN)
    obtain ⟨v,hv',hva,hve,_⟩ := event hc hd
    have hv : ∀ᶠ t in 𝓝 c, v t ∈ Ioo l n :=
      hva.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (hv'.symm ▸ hx))
    have hpair : ContinuousAt (fun t => (t,v t)) c := continuousAt_id.prodMk hva.continuousAt
    have hret : ∀ᶠ t in 𝓝 c, Cross (g.shift p t) (a t) (v t) := by
      rw [←hv'] at hf
      filter_upwards [he,hpos,hpair.eventually hf,hve] with t ht hpos hr heq
      exact ⟨ht,hpos,hr,sub_eq_zero.mp (heq.trans h₀)⟩
    have hneq : radialJet (g.gap p a) 1 (c,x) ≠ 0 := by
      simpa only [radialJet,iteratedDeriv_one] using! hd
    have hnear := (radialJet_analytic 1 hc).continuousAt.eventually_ne hneq
    rw [←hv'] at hnear
    filter_upwards [hret.filter_mono hf',hv.filter_mono hf',
      (hpair.eventually hnear).filter_mono hf'] with t hm hh hd
    have hs : SimpleRoot (delta (g.shift p t).field (a t)) (v t) :=
      ⟨sub_eq_zero.mpr hm.fix,by simpa only [radialJet,iteratedDeriv_one] using! hd⟩
    exact ⟨v t,v t,hh,hh,hm,hm,hs,hs,fun he => (hN he).elim⟩
  have h₁ : deriv (D c) x = 0 := d₁.trans (sub_eq_zero.mpr hN)
  obtain ⟨hh₂,hstrict⟩ := hn hN
  have h₂ : k*deriv (deriv (D c)) x < 0 := by rw [d₂]; exact hh₂
  let L := fun y => k*D c y
  have hL : AnalyticAt ℝ L x := analyticAt_const.mul hD
  have hL₀ : L x = 0 := by simp only [L,h₀,mul_zero]
  have hL₁ : deriv L x = 0 := by
    dsimp only [L]
    rw [deriv_const_mul_field,h₁,mul_zero]
  have hL₂ : deriv (deriv L) x < 0 := by
    have h : deriv L = (fun y => k*deriv (D c) y) :=
      funext fun y => by dsimp only [L]; rw [deriv_const_mul_field]
    rw [h,deriv_const_mul_field]
    exact h₂
  have hneq : radialJet (g.gap p a) 2 (c,x) ≠ 0 := by
    rw [radialJet,iteratedDeriv_succ (n:=1),iteratedDeriv_one]
    exact right_ne_zero_of_mul h₂.ne
  have hnear := (radialJet_analytic 2 hc).continuousAt.eventually_ne hneq
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp (hc.eventually_analyticAt.and (hf.and hnear))
  obtain ⟨i,j,hij,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hV (isOpen_Ioo.mem_nhds hx))
  have reg (t) (ht : t ∈ U) (y : ℝ) (hy : y ∈ Ioo i j) := hUV (a:=(t,y)) ⟨ht,(hsub hy).1⟩
  have smooth (t) (ht : t ∈ U) (y : ℝ) (hy : y ∈ Ioo i j) : AnalyticAt ℝ (D t) y :=
    (reg t ht y hy).1.comp (f:=fun u => (t,u)) (analyticAt_const.prod analyticAt_id)
  have hneg (y : ℝ) (hy : y ∈ Ioo i j) (hz : L y < 0) : ∀ᶠ t in f, k*D t y < 0 := by
    have hh : ContinuousAt (fun t => D t y) c :=
      (reg c (mem_of_mem_nhds hU) y hy).1.continuousAt.comp (f:=fun t => (t,y))
        (continuousAt_id.prodMk continuousAt_const)
    exact ((continuousAt_const.mul hh).eventually_mem (Iio_mem_nhds hz)).filter_mono hf'
  obtain ⟨s,hs,hs'⟩ := ((show ∀ᶠ y in 𝓝[<] x, y ∈ Ioo i x from Ioo_mem_nhdsLT hij.1).and
    (left_negative hL hL₀ hL₁.ge (fun _ => hL₂))).exists
  obtain ⟨v,hv,hv'⟩ := ((show ∀ᶠ y in 𝓝[>] x, y ∈ Ioo x j from Ioo_mem_nhdsGT hij.2).and
    (right_negative hL hL₀ hL₁.le (fun _ => hL₂))).exists
  have hlow : Icc s x ⊆ Ioo i j := fun _ h => ⟨hs.1.trans_le h.1,h.2.trans_lt hij.2⟩
  have hupp : Icc x v ⊆ Ioo i j := fun _ h => ⟨hij.1.trans_le h.1,h.2.trans_lt hv.2⟩
  filter_upwards [he.filter_mono hf',hpos.filter_mono hf',
    hf' hU,hneg s (hlow (left_mem_Icc.mpr hs.2.le)) hs',
    hneg v (hupp (right_mem_Icc.mpr hv.1.le)) hv',hstrict] with t he hpos ht hs' hv' hx'
  have hsign (u v : ℝ) (hu : k*u < 0) (hv : 0 < k*v) : u*v < 0 := by
    have he : (k*u)*(k*v)=u*v := by rcases hk with h|h <;> rw [h] <;> ring
    rw [←he]
    exact mul_neg_of_neg_of_pos hu hv
  obtain ⟨s',hi,hzi⟩ := simple_between hs.2 (fun u h => smooth t ht u (hlow h))
    (fun u h => (reg t ht u (hlow h)).2.2) (hsign _ _ hs' hx')
  obtain ⟨v',hj,hzj⟩ := simple_between hv.1 (fun u h => smooth t ht u (hupp h))
    (fun u h => (reg t ht u (hupp h)).2.2) (by rw [mul_comm]; exact hsign _ _ hv' hx')
  have hi' := hlow (Ioo_subset_Icc_self hi)
  have hj' := hupp (Ioo_subset_Icc_self hj)
  exact ⟨s',v',(hsub hi').2,(hsub hj').2,
    ⟨he,hpos,(reg t ht _ hi').2.1,sub_eq_zero.mp hzi.1⟩,
    ⟨he,hpos,(reg t ht _ hj').2.1,sub_eq_zero.mp hzj.1⟩,hzi,hzj,fun _ => hi.2.trans hj.1⟩

theorem split_returns {a : ℝ → Plane} {l n : ℝ} (hp : p.saddleRange) (hq : 0 < p.q)
    (hg : ∀ y > 0, 0 < g.eval y) (ha : AnalyticAt ℝ a c)
    (he : ∀ᶠ t in 𝓝 c, (g.shift p t).field.eval (a t) = 0)
    (R : Cross (g.shift p c) (a c) x)
    (hn : deriv (rayReturn (g.shift p c).field (a c)) x = 1 →
      iteratedDeriv 2 (rayReturn (g.shift p c).field (a c)) x < 0)
    (hx : x ∈ Ioo l n) :
    ∀ᶠ t in 𝓝[>] c, ∃ u v, u ∈ Ioo l n ∧ v ∈ Ioo l n ∧
      Cross (g.shift p t) (a t) u ∧ Cross (g.shift p t) (a t) v ∧
      SimpleRoot (delta (g.shift p t).field (a t)) u ∧ SimpleRoot (delta (g.shift p t).field (a t)) v ∧
      (deriv (rayReturn (g.shift p c).field (a c)) x = 1 → u < v) := by
  refine split_signed (𝓝[>] c) nhdsWithin_le_nhds 1 (.inl rfl) ha he R ?_ hx
  intro hN
  simp only [one_mul]
  exact ⟨hn hN,pos_right (x:=c) (f:=fun t => g.gap p a (t,x)) (sub_eq_zero.mpr R.fix)
    (Drive.increases ha ⟨hp.1,hq⟩ hg R hN)⟩

theorem split_minimum {a : ℝ → Plane} {l n : ℝ} (hp : p.saddleRange) (hq : 0 < p.q)
    (hg : ∀ y > 0, 0 < g.eval y) (ha : AnalyticAt ℝ a c)
    (he : ∀ᶠ t in 𝓝 c, (g.shift p t).field.eval (a t) = 0)
    (R : Cross (g.shift p c) (a c) x)
    (hn : deriv (rayReturn (g.shift p c).field (a c)) x = 1 →
      0 < iteratedDeriv 2 (rayReturn (g.shift p c).field (a c)) x)
    (hx : x ∈ Ioo l n) :
    ∀ᶠ t in 𝓝[<] c, ∃ u v, u ∈ Ioo l n ∧ v ∈ Ioo l n ∧
      Cross (g.shift p t) (a t) u ∧ Cross (g.shift p t) (a t) v ∧
      SimpleRoot (delta (g.shift p t).field (a t)) u ∧ SimpleRoot (delta (g.shift p t).field (a t)) v ∧
      (deriv (rayReturn (g.shift p c).field (a c)) x = 1 → u < v) := by
  refine split_signed (𝓝[<] c) nhdsWithin_le_nhds (-1) (.inr rfl) ha he R ?_ hx
  intro hN
  simp only [neg_one_mul,neg_lt_zero,neg_pos]
  refine ⟨hn hN,?_⟩
  have hz : g.gap p a (c,x) = 0 := sub_eq_zero.mpr R.fix
  have hd := Drive.increases ha ⟨hp.1,hq⟩ hg R hN
  have H := eventually_nhdsWithin_sign_eq_of_deriv_pos hd hz
  filter_upwards [H.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t h ht
  exact sign_eq_neg_one_iff.mp (h.trans (sign_neg (sub_neg.mpr ht)))

private theorem splits {b : Positive.Profile} (h : Positive.Represents p b) (hd : b.d < 0)
    {m : Plane} (hs : p.field.attractingFocus m) {u : ℝ} (a : Cross p m u) :
    ∃ (g : Drive) (z : ℝ → Plane), Path p g ∧
      ∀ {x l n : ℝ} (_ : Cross p m x) (_ : x ∈ Ioo l n),
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ i j, i ∈ Ioo l n ∧ j ∈ Ioo l n ∧
        Cross (g.shift p t) (z t) i ∧ Cross (g.shift p t) (z t) j ∧
        (deriv (rayReturn p.field m) x = 1 → i < j) := by
  have H := p.saddleRange_of_positive (h.A ▸ b.A_pos) (h.q ▸ b.q_pos) (h.q ▸ b.q_lt)
  obtain ⟨g,w⟩ := profile_path h hd (a.flights H)
  have hdet : 0 < (g.shift p 0).field.det m := by simpa only [Drive.zero] using good_det hs.1
  have he : (g.shift p 0).field.eval m = 0 := by simpa only [Drive.zero] using a.zero
  obtain ⟨z,hz,ha,he'⟩ := g.analytic_mark p H a.pos he hdet
  refine ⟨g,z,w,?_⟩
  intro x l n c hc
  have c' : Cross (g.shift p 0) (z 0) x := by simpa only [Drive.zero,hz] using c
  have hn : One.Stable.Neutral (g.shift p 0) := by simpa only [Drive.zero] using One.Stable.opposite_neutral h hd
  have hnear := split_returns H w.q w.S ha he' c' (hn (z 0) x c') hc
  simp only [Drive.zero,hz] at hnear
  filter_upwards [hnear] with t h
  obtain ⟨u,v,hu,hv,ha,hb,_,_,hn⟩ := h
  exact ⟨u,v,hu,hv,ha,hb,hn⟩

/-- The exclusion does not require any regular orbit to be hyperbolic. -/
theorem no_three {b : Positive.Profile} (h : Positive.Represents p b) (hd : b.d < 0)
    {m : Plane} (hs : p.field.attractingFocus m) {l u v : ℝ}
    (a : Cross p m l) (c : Cross p m u) (d : Cross p m v) (hl : l < u) (hu : u < v) :
    False := by
  by_cases he : deriv (rayReturn p.field m) l = 1 ∨ deriv (rayReturn p.field m) v = 1
  swap
  · exact simple_ends h hd hs a c d hl hu (not_or.mp he).1 (not_or.mp he).2
  obtain ⟨g,z,w,hz⟩ := splits h hd hs a
  obtain ⟨i,hli,hiu⟩ := exists_between hl
  obtain ⟨j,huj,hjv⟩ := exists_between hu
  have h₁ := hz a (show l ∈ Ioo 0 i from ⟨a.ray.pos,hli⟩)
  have h₂ := hz c (show u ∈ Ioo i j from ⟨hiu,huj⟩)
  have h₃ := hz d (show v ∈ Ioo j (v+1) from ⟨hjv,lt_add_one _⟩)
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t,ht,⟨l,l',hl,hl',a,a',ha⟩,⟨u,_,hu,_,c,_,_⟩,⟨v,v',hv,_,d,d',hd'⟩⟩ :=
    (ht.and (h₁.and (h₂.and h₃))).exists
  obtain ⟨b,hb,hd⟩ := w.profile ⟨ht.1.le,ht.2⟩
  rcases he with h|h
  · exact no_four hb hd a a' c d (ha h) (hl'.2.trans hu.1) (hu.2.trans hv.1)
  exact no_four hb hd a c d d' (hl.2.trans hu.1) (hu.2.trans hv.1) (hd' h)

private theorem profile_sink {b : Positive.Profile} (h : Positive.Represents p b) (hd : b.d < 0)
    {m : Plane} {x : ℝ} (a : Cross p m x) : p.field.attractingFocus m := by
  have H := p.saddleRange_of_positive (h.A ▸ b.A_pos) (h.q ▸ b.q_pos) (h.q ▸ b.q_lt)
  refine ⟨enclosed_good a.surrounds a.zero,?_⟩
  obtain ⟨v⟩ := Saddle.ray_data _ H a.zero a.pos a.ray.pos a.hit
  have hx := (Stable.rows v a.zero a.pos (sink_residue h hd)).sink.2
  rw [Params.mark_trace H a.pos a.zero]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hx) (add_pos zero_lt_one a.pos)) a.pos

/-- Two returns at different radii are necessarily simple. -/
theorem simple_pair {b : Positive.Profile} (h : Positive.Represents p b) (hd : b.d < 0)
    {m : Plane} {l v : ℝ} (a : Cross p m l) (d : Cross p m v) (hl : l < v) :
    deriv (rayReturn p.field m) l ≠ 1 ∧ deriv (rayReturn p.field m) v ≠ 1 := by
  obtain ⟨g,z,w,hz⟩ := splits h hd (profile_sink h hd a) a
  obtain ⟨i,hli,hiv⟩ := exists_between hl
  have h₁ := hz a (show l ∈ Ioo 0 i from ⟨a.ray.pos,hli⟩)
  have h₂ := hz d (show v ∈ Ioo i (v+1) from ⟨hiv,lt_add_one _⟩)
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t,ht,⟨l,l',hl,hl',a,a',ha⟩,⟨v,v',hv,_,d,d',hd'⟩⟩ := (ht.and (h₁.and h₂)).exists
  obtain ⟨b,hb,hd⟩ := w.profile ⟨ht.1.le,ht.2⟩
  have hs := profile_sink hb hd a
  exact ⟨fun h => no_three hb hd hs a a' d (ha h) (hl'.2.trans hv.1),
    fun h => no_three hb hd hs a d d' (hl.2.trans hv.1) (hd' h)⟩

/-- The sharp per-sink bound for the opposite-root chart. -/
theorem sink_count {b : Positive.Profile} (h : Positive.Represents p b) (hd : b.d < 0)
    {a : Plane} (ha : 0 < a.2) : ¬ 3 ≤ (p.field.nest a).encard := by
  classical
  intro h₃
  obtain ⟨Γ,hi,hg⟩ := Retention.enumerate (n := 3) h₃
  have hu (i : Fin 3) : Γ i ∈ p.field.nest a := hg i
  have hv (i : Fin 3) : ∃ r > (0:ℝ), launch a r ∈ Γ i := by
    obtain ⟨u,_,hu,hm⟩ := launches (hu i).1.1 (hu i).2.2
    exact ⟨u true,hu,hm true⟩
  choose x hx hx' using hv
  have hinj : Function.Injective x := by
    intro i j he
    exact hi ((hu i).1.1.eq_of_mem (hu j).1.1 (hx' i) (he.symm ▸ hx' j))
  let S := Finset.univ.image x
  have hcard : S.card = 3 := by simp [S,Finset.card_image_of_injective _ hinj]
  let y := S.orderEmbOfFin hcard
  have hh (i : Fin 3) : ∃ j, x j = y i := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem hcard i)
    exact ⟨j,hj⟩
  choose j hj using hh
  have hy (i : Fin 3) : 0 < y i := hj i ▸ hx (j i)
  have hy' (i : Fin 3) : launch a (y i) ∈ Γ (j i) := hj i ▸ hx' (j i)
  have ht (i : Fin 3) : Cross p a (y i) := by
    obtain ⟨⟨hg,_⟩,he,hs⟩ := hu (j i)
    exact ⟨he,ha,disk_return hg hs he (horiz p) (hy i) (hy' i) (y i) ⟨hy i,le_rfl⟩,
      periodic_fixed hg hs he (horiz p) (hy i) (hy' i)⟩
  exact no_three h hd (profile_sink h hd (ht 0)) (ht 0) (ht 1) (ht 2)
    (y.strictMono (by decide)) (y.strictMono (by decide))

end ChamberInputs.DriveTest
end
