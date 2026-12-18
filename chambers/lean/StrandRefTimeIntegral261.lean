/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Local copy of ChamberTimeIntegral.lean from the manuscript archive.
   Only imports have been renamed. -/
import StrandRefActualClock261
import StrandRefPhysicalRank261

/-! Physical adjoint integrals over the whole time intervals.
The change of variables between time and ordinate is proved separately on each open branch.
The complete pressure conclusions use a single neutral return and a solution at the saddle. -/
open FourCycles Set Filter MeasureTheory ChamberBranches ChamberActualClock ChamberPressure
open ChamberLoopBarrier (r mass first)
open ChamberResponse (actionA deltaA xpos fieldx vanishes)
open scoped Topology
noncomputable section
namespace ChamberTimeIntegral

variable {p : Params} {l u a b k t : ℝ} {f : Branch} {z : ℝ → Plane} {w : ℝ → ℝ}

section

/-- Velocities of the three chart parameters. -/
structure Column where
  A : ℝ
  e : ℝ
  j : ℝ

def perturb (p : Params) (c : Column) (x : Plane) :=
  (-c.A*x.1+c.e*x.2+c.j,c.A*p.t)

def det (x y : Plane) := x.1*y.2-x.2*y.1
def trace (p : Params) (z : ℝ → Plane) (a t : ℝ) := Real.exp (∫ s in t..a, p.field.trace (z s))
def clock (p : Params) (z : ℝ → Plane) (a : ℝ) (c : Column) (t : ℝ) :=
  trace p z a t*det (perturb p c (z t)) (p.field.eval (z t))
def row (p : Params) (f : Branch) (c : Column) (y : ℝ) :=
  c.A*actionA p f y + r p.q y*f.H y*(c.e*y+c.j)

theorem along (he : Equates p f z a t k) (hy : 0 < (z t).2) (hn : (p.field.eval (z t)).2 ≠ 0)
    (c : Column) :
    (p.field.eval (z t)).2*row p f c (z t).2=k*clock p z a c t := by
  have hx : xpos p (f.X (z t).2) (z t).2=(z t).1 := by
    unfold xpos
    rw [he.1,p.field_eval]
    change ((z t).1*(z t).2+p.A*p.t-p.A*p.t)/(z t).2=(z t).1
    rw [add_sub_cancel_right,mul_div_cancel_right₀ _ hy.ne']
  unfold row actionA clock trace perturb det
  rw [hx,he.1,he.2]
  simp only [fieldx,Prod.mk.eta]
  field_simp
  ring

structure Arc (p : Params) (f : Branch) (z : ℝ → Plane) (a k j l u : ℝ) (s : Set ℝ) : Prop where
  reads : ∀ t ∈ s, Equates p f z a t k
  image : (fun t => (z t).2) '' s = Ioo l u
  inj : InjOn (fun t => (z t).2) s
  sign : ∀ t ∈ s, |(p.field.eval (z t)).2| = j*(p.field.eval (z t)).2
  nz : ∀ t ∈ s, (p.field.eval (z t)).2 ≠ 0
  measurable : MeasurableSet s

theorem Arc.change {j : ℝ} {s : Set ℝ} (h : Arc p f z a k j l u s)
    (hz : p.field.Solution z) (hl : 0 < l) (hk : 0 < k) (hj : j ≠ 0)
    {c : Column} (hf : IntegrableOn (row p f c) (Ioo l u)) :
    IntegrableOn (clock p z a c) s ∧
      (∫ y in Ioo l u, row p f c y)=j*k*(∫ t in s, clock p z a c t) := by
  let Y := fun t => (z t).2
  let V := fun t => (p.field.eval (z t)).2
  have hd : ∀ t ∈ s, HasDerivWithinAt Y (V t) s t := fun t _ => (show HasDerivAt Y (V t) t from (hz t).snd).hasDerivWithinAt
  have hs : Y '' s=Ioo l u := h.image
  have hc : EqOn (fun t => |V t| • row p f c (Y t)) (fun t => j*k*clock p z a c t) s := by
    intro t ht
    have hy : (z t).2 ∈ Ioo l u := hs ▸ mem_image_of_mem _ ht
    simp only [V,Y,smul_eq_mul,h.sign _ ht,mul_assoc,along (h.reads _ ht) (hl.trans hy.1) (h.nz _ ht) c]
  have hm := (integrableOn_image_iff_integrableOn_abs_deriv_smul h.measurable hd h.inj (row p f c)).mp
    (by rwa [hs])
  have hi := hm.congr_fun hc h.measurable
  constructor
  · have he := hi.div_const (j*k)
    simpa only [mul_div_cancel_left₀ _ (mul_ne_zero hj hk.ne')] using! he
  rw [←hs,integral_image_eq_integral_abs_deriv_smul h.measurable hd h.inj,setIntegral_congr_fun h.measurable hc,
    integral_const_mul]

variable (B : Bundle p w l u b) (hp : -1 < p.q) (c : Column)

theorem integrable_row (hl : 0 < l) (ha : l < p.A) (hu : p.A < u) (hf : f.Curve p l u)
    (hn : ∀ y ∈ Ioo l u, f.H y ≠ 0) (h₀ : ∃ h, f.Turn l u l h)
    (h₁ : (∃ h, f.Turn l u u h) ∨ (f.Saddle p l u u ∧ f.Guard p l u)) (hp : -1 < p.q) :
    IntegrableOn (row p f c) (Ioo l u) := by
  have hi := Branch.integrable hl ha hu hf h₀ h₁
  have hz : vanishes f l u l := by
    obtain ⟨x,h⟩ := h₀
    simpa only [vanishes,zero_mul] using h.speed.mul h.common
  have ht : vanishes f l u u := by
    rcases h₁ with ⟨x,h⟩|h
    · simpa only [vanishes,zero_mul] using h.speed.mul h.common
    exact h.1.velocity
  have he := ChamberResponse.absoluteQ hp hf hl (ha.trans hu) hz ht hn hi
  let g := fun y : ℝ => r p.q y*(c.e*y+c.j)
  have hg : ContinuousOn g (Icc l u) := by
    intro y hy
    have hm := hl.trans_le hy.1
    have hd : ContinuousAt (r p.q) y :=
      (Real.hasDerivAt_rpow_const (p := -(2*p.q)) (Or.inl hm.ne')).continuousAt.div continuousAt_id hm.ne'
    exact (hd.mul ((continuousAt_const.mul continuousAt_id).add continuousAt_const)).continuousWithinAt
  have h := hi.continuousOn_mul_of_subset hg isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  have hd := (he.mono_set (show Ioo l u ⊆ Ioi 0 from fun _ h => hl.trans h.1)).const_mul c.A
  refine IntegrableOn.congr_fun (hd.add h) ?_ measurableSet_Ioo
  intro y hy
  unfold row g
  simp only [Pi.add_apply]
  ring

include hp in
theorem pair : IntegrableOn (row p B.f c) (Ioo l u) ∧ IntegrableOn (row p B.g c) (Ioo l u) := by
  obtain ⟨k,hh,hg⟩ := B.start
  constructor
  · apply integrable_row c B.lo B.sectionL B.sectionU B.rise (fun y hy => (B.signs _ hy).2.2.1.ne')
      ⟨k,hh⟩ _ hp
    rcases B.stop with ⟨a,h,_⟩|h
    · exact Or.inl ⟨a,h⟩
    exact Or.inr ⟨h.2.1,h.2.2.2.1⟩
  apply integrable_row c B.lo B.sectionL B.sectionU B.fall (fun y hy => (B.signs _ hy).2.2.2.ne')
    ⟨k,hg⟩ _ hp
  rcases B.stop with ⟨a,_,h⟩|h
  · exact Or.inl ⟨a,h⟩
  exact Or.inr ⟨h.2.2.1,h.2.2.2.2⟩

def read (M m : ℝ) := c.A*ChamberPhysicalRank.coefficient p B.f B.g+c.e*m+c.j*M

include hp in
theorem integral (hM : IntegrableOn (mass p.q w) (Ioi 0)) (hm : IntegrableOn (first p.q w) (Ioi 0))
    (hA : IntegrableOn (deltaA p B.f B.g) (Ioi 0)) :
    (∫ y in Ioo l u, row p B.f c y)-(∫ y in Ioo l u, row p B.g c y)=
      read B c (∫ y in Ioi 0, mass p.q w y) (∫ y in Ioi 0, first p.q w y) := by
  obtain ⟨hf,hg⟩ := pair B hp c
  let D := fun y => c.A*deltaA p B.f B.g y+c.e*first p.q w y+c.j*mass p.q w y
  have he (y : ℝ) : row p B.f c y-row p B.g c y=D y := by
    unfold row D deltaA first mass
    rw [←congrFun B.same y]
    unfold E; ring
  rw [←integral_sub hf hg]
  simp_rw [he]
  have hz (y : ℝ) (hy : y ∈ Ioi 0 \ Ioo l u) : D y=0 := by
    rw [←he]
    simp only [row,actionA,B.rise.outside _ hy.2,B.fall.outside _ hy.2,mul_zero,zero_mul,add_zero,sub_self]
  rw [←setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (show Ioo l u ⊆ Ioi 0 from fun _ h => B.lo.trans h.1) hz]
  have h₀ := hA.const_mul c.A
  have h₁ := hm.const_mul c.e
  have h₂ := hM.const_mul c.j
  have h₃ : IntegrableOn (fun y => c.A*deltaA p B.f B.g y+c.e*first p.q w y) (Ioi 0) := h₀.add h₁
  unfold D read ChamberPhysicalRank.coefficient
  rw [integral_add h₃ h₂,integral_add h₀ h₁,integral_const_mul,integral_const_mul,integral_const_mul]

include hp in
theorem sum {s t : Set ℝ} (hz : p.field.Solution z) (hk : 0 < k)
    (h₀ : Arc p B.f z a k 1 l u s) (h₁ : Arc p B.g z a k (-1) l u t)
    (hM : IntegrableOn (mass p.q w) (Ioi 0)) (hm : IntegrableOn (first p.q w) (Ioi 0))
    (hA : IntegrableOn (deltaA p B.f B.g) (Ioi 0)) :
    IntegrableOn (clock p z a c) s ∧ IntegrableOn (clock p z a c) t ∧
    k*((∫ y in s, clock p z a c y)+(∫ y in t, clock p z a c y))=
      read B c (∫ y in Ioi 0, mass p.q w y) (∫ y in Ioi 0, first p.q w y) := by
  obtain ⟨hf,hg⟩ := pair B hp c
  obtain ⟨hu,he⟩ := h₀.change hz B.lo hk (by norm_num) hf
  obtain ⟨hv,hd⟩ := h₁.change hz B.lo hk (by norm_num) hg
  refine ⟨hu,hv,?_⟩
  rw [←integral B hp c hM hm hA,he,hd]
  ring
section
variable {Γ : Orbit} {c : ChamberRight.Homoclinic p} {P : ℝ → ℝ} {s₀ : ℝ}

theorem closed (v : ChamberLoopGeometry.Data Γ c) (hr : ReturnAt p.field Γ P s₀) (hn : deriv P s₀=1)
    (B : Bundle p w (p.A-v.d.low) (p.A+v.d.high) b) :
    ∃ K > (0:ℝ),
      Arc p B.f v.L.z v.d.a K 1 (p.A-v.d.low) (p.A+v.d.high) (Ioo v.d.a v.d.b) ∧
      Arc p B.g v.L.z v.d.a K (-1) (p.A-v.d.low) (p.A+v.d.high) (Ioo v.d.b v.d.c) := by
  obtain ⟨K,hK,hr,hf⟩ := neutral v hr hn B
  let d := v.d
  have hl : p.A-d.low=d.lo := by unfold Saddle.TwoArcs.low; ring
  have hu : p.A+d.high=d.hi := by unfold Saddle.TwoArcs.high; ring
  refine ⟨K,hK,⟨hr,?_,d.rising_mono.injOn.mono Ioo_subset_Icc_self,?_,
    fun _ ht => (d.rising _ ht).ne',measurableSet_Ioo⟩,
    ⟨hf,?_,d.falling_anti.injOn.mono Ioo_subset_Icc_self,?_,fun _ ht => (d.falling _ ht).ne,measurableSet_Ioo⟩⟩
  · change d.y '' Ioo d.a d.b=Ioo (p.A-d.low) (p.A+d.high)
    rw [hl,hu]
    apply Subset.antisymm _ (intermediate_value_Ioo d.ab.le d.y_cont.continuousOn)
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨d.rising_mono (left_mem_Icc.mpr d.ab.le) (Ioo_subset_Icc_self hx) hx.1,
      d.rising_mono (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr d.ab.le) hx.2⟩
  · exact fun t ht => (abs_of_pos (d.rising t ht)).trans (one_mul _).symm
  · change d.y '' Ioo d.b d.c=Ioo (p.A-d.low) (p.A+d.high)
    rw [hl,hu,←d.cy]
    apply Subset.antisymm _ (intermediate_value_Ioo' d.bc.le d.y_cont.continuousOn)
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨d.falling_anti (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr d.bc.le) hx.2,
      d.falling_anti (left_mem_Icc.mpr d.bc.le) (Ioo_subset_Icc_self hx) hx.1⟩
  exact fun t ht => (abs_of_neg (d.falling t ht)).trans (neg_one_mul _).symm

theorem reaches (c : ChamberRight.Homoclinic p) {j y : ℝ} (hj : j^2=1)
    (hy : y ∈ Ioo (p.A-c.M) (p.A+c.h)) : ∃ t > (0:ℝ), (c.z (j*t)).2=y := by
  let f := fun t => (c.z (j*t)).2
  have hc : Continuous c.z := continuous_iff_continuousAt.mpr (fun t => (c.ode t).continuousAt)
  have hf : Continuous f := hc.snd.comp (continuous_const.mul continuous_id)
  have ht : Tendsto f atTop (𝓝 (p.A+c.h)) := (continuous_snd.tendsto _).comp (c.stop j hj)
  obtain ⟨t,ht,he⟩ := ((eventually_gt_atTop (0:ℝ)).and (ht.eventually (Ioi_mem_nhds hy.2))).exists
  have hh : f 0<y := by unfold f; rw [mul_zero,c.turn]; exact hy.1
  obtain ⟨s,hs,h⟩ := intermediate_value_Ioo ht.le hf.continuousOn ⟨hh,he⟩
  exact ⟨s,hs.1,h⟩

theorem homoclinic_solo (hs : p.saddleRange)
    (B : Bundle p w (p.A-c.M) (p.A+c.h) b) :
    ∃ K > (0:ℝ),
      Arc p B.f c.z 0 K 1 (p.A-c.M) (p.A+c.h) (Ioi 0) ∧
      Arc p B.g c.z 0 K (-1) (p.A-c.M) (p.A+c.h) (Iio 0) := by
  obtain ⟨K,hK,hr,hf⟩ := infinite_solo hs B
  let Y := fun t => (c.z t).2
  have hd (t : ℝ) : HasDerivAt Y (p.field.eval (c.z t)).2 t := (c.ode t).snd
  have h₀ (t : ℝ) (ht : 0 < t) : 0 < (p.field.eval (c.z t)).2 := by
    simpa only [one_mul] using c.advance 1 t (by norm_num) ht
  have h₁ (t : ℝ) (ht : t < 0) : (p.field.eval (c.z t)).2 < 0 := by
    simpa only [neg_one_mul,neg_neg,neg_pos] using c.advance (-1) (-t) (by norm_num) (neg_pos.mpr ht)
  have h₂ : StrictMonoOn Y (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _) (fun t _ => (hd t).continuousAt.continuousWithinAt)
    rw [interior_Ioi]
    exact fun t ht => (hd t).deriv.symm ▸ h₀ t ht
  have h₃ : StrictAntiOn Y (Iio 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Iio _) (fun t _ => (hd t).continuousAt.continuousWithinAt)
    rw [interior_Iio]
    exact fun t ht => (hd t).deriv.symm ▸ h₁ t ht
  refine ⟨K,hK,⟨hr,?_,h₂.injOn,fun t ht => (abs_of_pos (h₀ _ ht)).trans (one_mul _).symm,
    fun _ ht => (h₀ _ ht).ne',measurableSet_Ioi⟩,
    ⟨hf,?_,h₃.injOn,fun t ht => (abs_of_neg (h₁ _ ht)).trans (neg_one_mul _).symm,
    fun _ ht => (h₁ _ ht).ne,measurableSet_Iio⟩⟩
  · ext y; constructor
    · rintro ⟨x,hx,rfl⟩
      simpa only [one_mul] using projected c (j := 1) (by norm_num) hx
    intro hy
    obtain ⟨x,hx,he⟩ := reaches c (j := 1) (by norm_num) hy
    exact ⟨x,hx,by simpa only [one_mul] using he⟩
  ext y; constructor
  · rintro ⟨x,hx,rfl⟩
    simpa only [neg_one_mul,neg_neg] using projected c (j := -1) (by norm_num) (neg_pos.mpr hx)
  intro hy
  obtain ⟨x,hx,he⟩ := reaches c (j := -1) (by norm_num) hy
  exact ⟨-x,neg_neg_of_pos hx,by simpa only [neg_one_mul] using he⟩

theorem homoclinic (v : ChamberLoopGeometry.Data Γ c)
    (B : Bundle p w (p.A-c.M) (p.A+c.h) b) :
    ∃ K > (0:ℝ),
      Arc p B.f c.z 0 K 1 (p.A-c.M) (p.A+c.h) (Ioi 0) ∧
      Arc p B.g c.z 0 K (-1) (p.A-c.M) (p.A+c.h) (Iio 0) :=
  homoclinic_solo v.hp B

theorem trace_deriv (hz : p.field.Solution z) (a t : ℝ) :
    HasDerivAt (trace p z a) (-p.field.trace (z t)*trace p z a t) t := by
  have he : Continuous z := continuous_iff_continuousAt.mpr (fun t => (hz t).continuousAt)
  have hf : Continuous (fun t => p.field.trace (z t)) := by unfold Field.trace Poly.dx Poly.dy; fun_prop
  refine (intervalIntegral.integral_hasDerivAt_left (hf.intervalIntegrable t a)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).exp.congr_deriv ?_
  exact mul_comm _ _

theorem clock_cont (hz : p.field.Solution z) (a : ℝ) (d : Column) : Continuous (clock p z a d) := by
  have he : Continuous z := continuous_iff_continuousAt.mpr (fun t => (hz t).continuousAt)
  have hf : Continuous (trace p z a) := continuous_iff_continuousAt.mpr (fun t => (trace_deriv hz a t).continuousAt)
  unfold clock perturb det Field.eval Poly.eval
  fun_prop

variable {M m d S : ℝ}

theorem periodic_of_pos (hp : -1 < p.q) (v : ChamberLoopGeometry.Data Γ c)
    (hr : ReturnAt p.field Γ P s₀) (hn : deriv P s₀=1)
    (B : Bundle p w (p.A-v.d.low) (p.A+v.d.high) b)
    (hM : IntegrableOn (mass p.q w) (Ioi 0)) (hm : IntegrableOn (first p.q w) (Ioi 0))
    (hA : IntegrableOn (deltaA p B.f B.g) (Ioi 0)) :
    ∃ K > (0:ℝ), ∀ e, K*(∫ t in v.d.a..v.d.c, clock p v.L.z v.d.a e t)=
      read B e (∫ y in Ioi 0, mass p.q w y) (∫ y in Ioi 0, first p.q w y) := by
  obtain ⟨k,hk,hi,ho⟩ := closed v hr hn B
  refine ⟨k,hk,fun e => ?_⟩
  obtain ⟨_,_,hh⟩ := sum B hp e v.L.ode hk hi ho hM hm hA
  have hf := clock_cont v.L.ode v.d.a e
  rw [←intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ v.d.b)
    (hf.intervalIntegrable _ _),intervalIntegral.integral_of_le v.d.ab.le,
    intervalIntegral.integral_of_le v.d.bc.le,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  exact hh

theorem unbounded_solo_of_pos (hp : -1 < p.q) (hs : p.saddleRange)
    (B : Bundle p w (p.A-c.M) (p.A+c.h) b)
    (hM : IntegrableOn (mass p.q w) (Ioi 0)) (hm : IntegrableOn (first p.q w) (Ioi 0))
    (hA : IntegrableOn (deltaA p B.f B.g) (Ioi 0)) :
    ∃ K > (0:ℝ), ∀ e, Integrable (clock p c.z 0 e) ∧ K*(∫ t, clock p c.z 0 e t)=
      read B e (∫ y in Ioi 0, mass p.q w y) (∫ y in Ioi 0, first p.q w y) := by
  obtain ⟨k,hk,hi,ho⟩ := homoclinic_solo hs B
  refine ⟨k,hk,fun e => ?_⟩
  obtain ⟨hr,hf,hh⟩ := sum B hp e c.ode hk hi ho hM hm hA
  have he : IntegrableOn (clock p c.z 0 e) (Ici 0) := (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hr
  have h : Integrable (clock p c.z 0 e) := by
    rw [←integrableOn_univ,←Iio_union_Ici (a := (0:ℝ))]
    exact integrableOn_union.mpr ⟨hf,he⟩
  refine ⟨h,?_⟩
  rw [←integral_add_compl (s := Ici 0) measurableSet_Ici h,compl_Ici,integral_Ici_eq_integral_Ioi]
  exact hh

theorem unbounded_of_pos (hp : -1 < p.q) (v : ChamberLoopGeometry.Data Γ c)
    (B : Bundle p w (p.A-c.M) (p.A+c.h) b)
    (hM : IntegrableOn (mass p.q w) (Ioi 0)) (hm : IntegrableOn (first p.q w) (Ioi 0))
    (hA : IntegrableOn (deltaA p B.f B.g) (Ioi 0)) :
    ∃ K > (0:ℝ), ∀ e, Integrable (clock p c.z 0 e) ∧ K*(∫ t, clock p c.z 0 e t)=
      read B e (∫ y in Ioi 0, mass p.q w y) (∫ y in Ioi 0, first p.q w y) :=
  unbounded_solo_of_pos hp v.hp B hM hm hA

theorem periodic (hp : ChamberCollision.Basic p) (v : ChamberLoopGeometry.Data Γ c)
    (hr : ReturnAt p.field Γ P s₀) (hn : deriv P s₀=1)
    (B : Bundle p w (p.A-v.d.low) (p.A+v.d.high) b)
    (W : ChamberAscent.Row p.q p.A w M m d S) (hA : IntegrableOn (deltaA p B.f B.g) (Ioi 0)) :
    ∃ K > (0:ℝ), ∀ e, K*(∫ t in v.d.a..v.d.c, clock p v.L.z v.d.a e t)=read B e M m := by
  have he := periodic_of_pos (by linarith only [hp.qpos]) v hr hn B W.nrm.1 W.ave.1 hA
  rwa [W.nrm.2,W.ave.2] at he

theorem unbounded (hp : ChamberCollision.Basic p) (v : ChamberLoopGeometry.Data Γ c)
    (B : Bundle p w (p.A-c.M) (p.A+c.h) b)
    (W : ChamberAscent.Row p.q p.A w M m d S) (hA : IntegrableOn (deltaA p B.f B.g) (Ioi 0)) :
    ∃ K > (0:ℝ), ∀ e, Integrable (clock p c.z 0 e) ∧ K*(∫ t, clock p c.z 0 e t)=read B e M m := by
  have he := unbounded_of_pos (by linarith only [hp.qpos]) v B W.nrm.1 W.ave.1 hA
  rwa [W.nrm.2,W.ave.2] at he

end

end

section

open ChamberPhysicalRank (coefficient crossing retains decreasing)
open ChamberResponse (yA ye yj stationary)
variable {Γ : Orbit} {c : ChamberRight.Homoclinic p} {P : ℝ → ℝ} {s v : ℝ}

def orbit (u : ChamberLoopGeometry.Data Γ c) (X : Column) :=
  ∫ t in u.d.a..u.d.c, clock p u.L.z u.d.a X t
def loop (c : ChamberRight.Homoclinic p) (X : Column) :=
  ∫ t, clock p c.z 0 X t

def aDir : Column := ⟨1,0,0⟩
def eDir : Column := ⟨0,1,0⟩
def jDir : Column := ⟨0,0,1⟩
def step (p : Params) (t j : ℝ) : Column := ⟨-yA p,t-ye p,j-yj p⟩
def slope (f : Column → ℝ) (c : Column) := f c/f jDir

structure Basis (f : Column → ℝ) (a m : ℝ) : Prop where
  pos : 0 < f jDir
  exact_row : ∀ X, slope f X=X.A*a+X.e*m+X.j

namespace Basis
variable {f : Column → ℝ} {a m k : ℝ}

theorem of_weight (hk : 0 < k) (he : ∀ X : Column, k*f X=X.A*a+X.e*m+X.j*1) :
    Basis f a m := by
  have hj : k*f jDir=1 := by simpa only [jDir,zero_mul,one_mul,zero_add] using he jDir
  have hp := pos_of_mul_pos_right (show 0 < k*f jDir by rw [hj]; exact zero_lt_one) hk.le
  refine ⟨hp,fun X => ?_⟩
  unfold slope
  rw [div_eq_iff hp.ne']
  apply mul_left_cancel₀ hk.ne'
  rw [he X,mul_one, mul_left_comm k,hj,mul_one]

theorem axes (h : Basis f a m) : slope f aDir=a ∧ slope f eDir=m := by
  simp only [h.exact_row,aDir,eDir,one_mul,zero_mul,add_zero,zero_add,and_self]

theorem zero (h : Basis f a m) {X : Column} (he : X.A*a+X.e*m+X.j=0) : f X=0 := by
  have ht := (h.exact_row X).trans he
  exact (div_eq_zero_iff.mp ht).resolve_right h.pos.ne'

theorem plus (h : Basis f a m) {X : Column} (he : 0 < X.A*a+X.e*m+X.j) : 0 < f X := by
  have ht := he.trans_eq (h.exact_row X).symm
  exact (div_pos_iff_of_pos_right h.pos).mp ht
end Basis

def Regular (f : Column → ℝ) := Basis f (slope f aDir) (slope f eDir)
theorem Basis.regular {f : Column → ℝ} {a m : ℝ} (h : Basis f a m) : Regular f := by
  unfold Regular; rw [h.axes.1,h.axes.2]; exact h

def Separate (f g : Column → ℝ) (p : Params) (v : ℝ) : Prop :=
  crossing (slope f aDir) (slope g aDir) (stationary p (-v)) (slope f eDir) (slope g eDir) v ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℝ, |z| < ε → ∃ e j : ℝ,
      f ⟨1,e,j⟩=0 ∧ 0<g ⟨1,e,j⟩ ∧ stationary p (-v)-e*v+j=z

def Ascent (f g : Column → ℝ) (p : Params) : Prop :=
  Regular f ∧ Regular g ∧ 0 < -yA p ∧
    (∃ t j, f (step p t j)=0 ∧ 0<g (step p t j)) ∧
    (ChamberCoercive.Large p.q p.A → ∃ t j, f (step p t j)=0 ∧ 0<g (step p t j) ∧ decreasing p t j)

theorem separate {f g : Column → ℝ} {i o μ m : ℝ}
    (hi : Basis f i μ) (ho : Basis g o m) (hc : crossing i o (stationary p (-v)) μ m v) :
    Separate f g p v := by
  unfold Separate
  rw [hi.axes.1,hi.axes.2,ho.axes.1,ho.axes.2]
  obtain ⟨ε,hε,hx⟩ := hc.2
  refine ⟨hc,ε,hε,fun z hz => ?_⟩
  obtain ⟨e,j,h₀,h₁,h₂⟩ := hx z hz
  refine ⟨e,j,hi.zero ?_,ho.plus ?_,h₂⟩
  · simpa only [one_mul] using h₀
  simpa only [one_mul] using h₁

theorem ascent {f g : Column → ℝ} {i o μ m : ℝ}
    (hi : Basis f i μ) (ho : Basis g o m) (hk : 0 < -yA p)
    (hz : ∃ t j, retains p i o μ m t j)
    (hU : ChamberCoercive.Large p.q p.A → ∃ t j, retains p i o μ m t j ∧ decreasing p t j) :
    Ascent f g p := by
  obtain ⟨t,j,h⟩ := hz
  refine ⟨hi.regular,ho.regular,hk,⟨t,j,hi.zero h.1,ho.plus h.2⟩,fun hh => ?_⟩
  obtain ⟨t,j,h,h'⟩ := hU hh
  exact ⟨t,j,hi.zero h.1,ho.plus h.2,h'⟩

def Complete (u : ChamberLoopGeometry.Data Γ c) : Prop :=
  (∀ X, Integrable (clock p c.z 0 X)) ∧ Ascent (orbit u) (loop c) p ∧
  (∀ v : ℝ, 0<v → p.R (-v)=0 → deriv p.R (-v)=0 → Separate (orbit u) (loop c) p v)

theorem path (hp : p.indefinite) {z : Plane}
    (heq : p.field.eval z=0) (hsink : p.field.trace z<0) (hy : 0 < z.2)
    (hsur : Surrounds Γ z) (hr : ReturnAt p.field Γ P s) (hn : deriv P s=1)
    (a : ChamberHomoclinic.Path p b) :
    ∃ (c : ChamberRight.Homoclinic p) (u : ChamberLoopGeometry.Data Γ c),
      p.A+c.h=b ∧ (∃ t : ℝ, c.z=fun s => a.z (s+t)) ∧ Complete u := by
  obtain ⟨ha,c,u,h,hshift,⟨hk,i,o,hI,hO,hg,hL⟩,hC⟩ :=
    ChamberPhysicalRank.path hp heq hsink hy hsur hr hn a
  have hb := ChamberCollision.Basic.of_indefinite hp
  let d := ChamberBranches.orbit u hr hn i.pos
  let k := positive_loop u ha hp.2.1 o.pos
  obtain ⟨ki,hi,hd⟩ := periodic hb u hr hn d i.row hI
  obtain ⟨ko,ho,he⟩ := unbounded hb u k o.row hO
  have h₀ : Basis (orbit u) (coefficient p d.f d.g) i.m := Basis.of_weight hi hd
  have h₁ : Basis (loop c) (coefficient p k.f k.g) o.m := Basis.of_weight ho (fun X => (he X).2)
  refine ⟨c,u,h,hshift,(fun X => (he X).1),ascent h₀ h₁ hk hg hL,?_⟩
  intro v hv hr₀ hr₁
  obtain ⟨i,o,_,hI,hO,hsep⟩ := hC v hv hr₀ hr₁
  let d' := ChamberBranches.orbit u hr hn i.pos
  let k' := positive_loop u ha hp.2.1 o.pos
  obtain ⟨ki',hi',hd'⟩ := periodic hb u hr hn d' i.row hI
  obtain ⟨ko',ho',he'⟩ := unbounded hb u k' o.row hO
  exact separate (Basis.of_weight hi' hd') (Basis.of_weight ho' (fun X => (he' X).2)) hsep

end

end ChamberTimeIntegral
