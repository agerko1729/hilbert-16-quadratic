/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Local copy of ChamberAscentRows.lean from the manuscript archive.
   Only imports have been renamed. -/
import StrandRefPressure261

/-!
Pole and mass estimates for any of the paired physical branches
in ChamberPressure. No limiting approximation of the double
root is needed: the field on the secant gives a one-sided
barrier for the ascending velocity.
-/

namespace ChamberAscentRows
noncomputable section
open FourCycles Set Filter MeasureTheory ChamberPressure
open scoped Topology
variable {p : Params}

private def a (p : Params) (u v : ℝ) := p.A*p.t/(u*v)
private def line (p : Params) (u v y : ℝ) := a p u v*(u-v-y)
private def gap (p : Params) (u v : ℝ) (z : Plane) := z.1-line p u v z.2
private def coeff (p : Params) (u v : ℝ) (z : Plane) :=
  p.q*(z.1+line p u v z.2)+1-p.A+(1+a p u v)*z.2
def cap (p : Params) (u v y : ℝ) := p.A*p.t*(1-y/u)*(1+y/v)

variable {u v y : ℝ}

private theorem qgap (hu : 0 < u) (hv : 0 < v) (z : Plane) :
    (p.field.eval z).2=cap p u v z.2+z.2*gap p u v z := by
  rw [p.field_eval]
  unfold cap gap line a
  simp only [div_eq_mul_inv, Params.t]
  field_simp
  ring

private theorem ends (hu : 0 < u) (hv : 0 < v) :
    line p u v u=p.xNull u ∧ line p u v (-v)=p.xNull (-v) := by
  unfold line a
  rw [p.xNull_eq,p.xNull_eq]
  constructor <;> field_simp <;> ring

/-- Normal component of the quadratic field on the secant. -/
private theorem velocity (hu : 0 < u) (hv : 0 < v) (hr : p.R (-v)=0) (hs : p.R u=0)
    (z : Plane) :
    (p.field.eval z).1+a p u v*(p.field.eval z).2 =
      coeff p u v z*gap p u v z +
      (a p u v+p.k*(a p u v)^2-p.C)*(z.2+v)*(u-z.2) := by
  let g (y : ℝ) := (p.field.eval (line p u v y,y)).1 +
    a p u v*(p.field.eval (line p u v y,y)).2
  have he1 : g u=0 := by
    simp only [g,(ends (p:=p) hu hv).1,p.field_nullcline hu.ne',hs,mul_zero,add_zero]
  have he2 : g (-v)=0 := by
    simp only [g,(ends (p:=p) hu hv).2,p.field_nullcline (neg_ne_zero.mpr hv.ne'),hr,mul_zero,add_zero]
  apply mul_left_cancel₀ (add_pos hu hv).ne'
  have h : (u+v)*((p.field.eval z).1+a p u v*(p.field.eval z).2) =
      (u+v)*(coeff p u v z*gap p u v z +
        (a p u v+p.k*(a p u v)^2-p.C)*(z.2+v)*(u-z.2)) +
      (z.2+v)*g u+(u-z.2)*g (-v) := by
    simp only [g,coeff,gap,p.field_eval,line,Params.k]
    ring
  rwa [he1,he2,mul_zero,mul_zero,add_zero,add_zero] at h

def K (p : Params) (v : ℝ) := v/(p.A+v)
private def U (p : Params) (y : ℝ) := y^(-(2*p.q))

private theorem bracket (hA : 1 < p.A) (hu : p.A < u) (hv : 0 < v)
    (hy : y ∈ Ioo 0 u) {T Z : ℝ} (hz : 0 < Z) (hT : Z ≤ T) :
    T*(1-y/u)*(y+v) <
      (1+y)*(T*(y+v)-Z*(y-p.A)*((u+v)/(u-p.A))) := by
  have hA₀ := zero_lt_one.trans hA
  have hu₀ := hA₀.trans hu
  have hsub := sub_pos.mpr hu
  have h₀ := hy.1
  have ht := hz.trans_le hT
  rcases le_or_gt y p.A with ha | ha
  · have hb : Z*(y-p.A)*((u+v)/(u-p.A)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hz.le (sub_nonpos.mpr ha)) (by positivity)
    have hd : 1-y/u < 1+y := by linarith only [h₀,div_pos h₀ hu₀]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1+y by positivity) hb,
      mul_lt_mul_of_pos_right hd (mul_pos ht (add_pos h₀ hv))]
  calc
    _ < T*(u-y)*((1+y)*(p.A+v)/(u-p.A)) := by
      have hv₁ : y+v < (1+y)*(p.A+v) := by
        linarith only [hA₀,mul_pos h₀ (sub_pos.mpr hA),mul_pos h₀ hv]
      have hv₂ : (y+v)/u < (1+y)*(p.A+v)/(u-p.A) :=
        (div_lt_div_of_pos_right hv₁ hu₀).trans_le (by gcongr; exact sub_le_self _ hA₀.le)
      rw [show T*(1-y/u)*(y+v)=T*(u-y)*((y+v)/u) by field_simp]
      exact mul_lt_mul_of_pos_left hv₂ (mul_pos ht (sub_pos.mpr hy.2))
    _ = (1+y)*(T*(y+v)-T*(y-p.A)*((u+v)/(u-p.A))) := by field_simp; ring
    _ ≤ _ := by
      have h := sub_pos.mpr ha
      gcongr

/-- The corrected integrand is regular through the damping section.
No branch weights or pressure identities enter the pointwise test. -/
theorem pointwise (hq : 0 < p.q) (hA : 1 < p.A) (hu : p.A < u) (hv : 0 < v)
    (hy : y ∈ Ioo 0 u) {Q : ℝ} (hcap : Q ≤ cap p u v y) :
    (1+2*p.q)*K p v*ChamberLoopBarrier.r p.q y*Q <
      y^(-(2*p.q))*(1+y)-ChamberLoopBarrier.B p.q p.A u*p.h y -
      K p v*p.h y*(y^(-(2*p.q))-u^(-(2*p.q))) := by
  have hA₀ := zero_lt_one.trans hA
  have hu₀ := hA₀.trans hu
  have h₀ := hy.1
  have hsub := sub_pos.mpr hu
  have hpow : U p u < U p y := Real.rpow_lt_rpow_of_neg h₀ hy.2 (by linarith)
  have hb := bracket hA hu hv hy (show 0 < U p u by unfold U; positivity) hpow.le
  have hK : 0 < K p v := by unfold K; positivity
  have hK' : 0 < 1-K p v := by unfold K; field_simp; linarith only [hA₀]
  have hr := ChamberLoopBarrier.rpos (q:=p.q) h₀
  calc
    _ ≤ (1+2*p.q)*K p v*ChamberLoopBarrier.r p.q y*cap p u v y := by gcongr
    _ = ((1-K p v)/y)*(U p y*(1-y/u)*(y+v)) := by
      unfold cap K ChamberLoopBarrier.r U Params.t
      field_simp; ring
    _ < ((1-K p v)/y)*((1+y)*(U p y*(y+v)-U p u*(y-p.A)*((u+v)/(u-p.A)))) :=
      mul_lt_mul_of_pos_left hb (div_pos hK' h₀)
    _ = _ := by
      unfold K U Params.h ChamberLoopBarrier.B
      rw [show 1-2*p.q=1+ -(2*p.q) by ring,Real.rpow_add hu₀,Real.rpow_one]
      field_simp; ring

private theorem DU (hy : 0 < y) : HasDerivAt (U p) (-2*p.q*ChamberLoopBarrier.r p.q y) y := by
  convert! (hasDerivAt_id y).rpow_const (p := -(2*p.q)) (.inl hy.ne') using 1
  rw [id_eq, Real.rpow_sub hy,Real.rpow_one]
  unfold ChamberLoopBarrier.r
  ring

private theorem gap_K (hq : 0 < p.q) (hA : 0 < p.A) (hv : 0 < v) :
    ChamberAscent.Kv p.q p.A v < K p v := by
  unfold K ChamberAscent.Kv
  field_simp
  linarith only [hv, mul_pos hq (add_pos hA hv)]

variable {l b : ℝ} {f g : Branch}

structure Pair (p : Params) (f g : Branch) (l u b : ℝ) : Prop where
  lo : 0 < l
  sectionL : l < p.A
  sectionU : p.A < u
  top : u ≤ b
  rise : f.Curve p l u
  fall : g.Curve p l u
  signs : ∀ y ∈ Ioo l u, 0 < f.X y ∧ g.X y < 0 ∧ 0 < f.H y ∧ 0 < g.H y
  start : ∃ h, f.Turn l u l h ∧ g.Turn l u l h
  stop : (∃ h, f.Turn l u u h ∧ g.Turn l u u h) ∨
    (u=b ∧ f.Saddle p l u u ∧ g.Saddle p l u u)

theorem preserve {x y : ℝ} {G d h : ℝ → ℝ} (hxy : x < y)
    (hc : ContinuousOn d (Icc x y)) (h₀ : G x < 0)
    (hg : ∀ t ∈ Icc x y, HasDerivAt G (d t*G t+h t) t ∧ h t ≤ 0) : G y < 0 := by
  obtain ⟨a,ha,hd⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hxy.le) hc
  let b := 1-d a
  let F (t : ℝ) := Real.exp (b*t)*G t
  let H (t : ℝ) := Real.exp (b*t)*((b+d t)*G t+h t)
  have hF (t : ℝ) (ht : t ∈ Icc x y) : HasDerivAt F (H t) t := by
    refine ((((hasDerivAt_id' t).const_mul b).exp).fun_mul (hg t ht).1).congr_deriv ?_
    unfold H; ring
  have hf₀ : F x < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) h₀
  have hh (t : ℝ) (ht : t ∈ Icc x y) (he : F t=F x) : H t<0 := by
    have ht' : G t < 0 := neg_of_mul_neg_right (he.trans_lt hf₀) (Real.exp_pos _).le
    have hb : 0 < b+d t := by unfold b; linarith only [show d a ≤ d t from hd ht]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (add_neg_of_neg_of_nonpos
      (mul_neg_of_pos_of_neg hb ht') (hg t ht).2)
  have hh' := (Barriers.fence hF le_rfl hh y ⟨hxy,le_rfl⟩).trans hf₀
  exact neg_of_mul_neg_right hh' (Real.exp_pos _).le

private theorem barrier {x z : ℝ} {G d h : ℝ → ℝ} {D L U : ℝ}
    (hx : x ∈ Ioo l u) (hz : z ∈ Ioo l u)
    (hg : ∀ t ∈ Ioo l u, HasDerivAt G (d t*G t+D*h t) t)
    (hd : ContinuousOn d (Ioo l u)) (hh : ∀ t ∈ Ioo l u, 0 < h t)
    (hleft : Tendsto G (𝓝[Ioo l u] l) (𝓝 L)) (hL : L < 0)
    (hright : Tendsto G (𝓝[Ioo l u] u) (𝓝 U)) (hU : U ≤ 0)
    (hhi : ∀ y ∈ Ioo z u, 0 < d y) : G x ≤ 0 := by
  have hlu := hx.1.trans hx.2
  have : (𝓝[Ioo l u] l).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT hlu]; infer_instance
  have : (𝓝[Ioo l u] u).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT hlu]; infer_instance
  have sub {s t : ℝ} (hs : s ∈ Ioo l u) (ht : t ∈ Ioo l u) : Icc s t ⊆ Ioo l u :=
    fun _ hy => ⟨hs.1.trans_le hy.1,hy.2.trans_lt ht.2⟩
  rcases le_or_gt D 0 with hD | hD
  · have hi : ∀ᶠ t in 𝓝[Ioo l u] l, t ∈ Ioo l u ∧ t < x ∧ G t < 0 := by
      filter_upwards [eventually_mem_nhdsWithin,(eventually_lt_nhds hx.1).filter_mono nhdsWithin_le_nhds,
        hleft.eventually (Iio_mem_nhds hL)] with t h₁ h₂ h₃
      exact ⟨h₁,h₂,h₃⟩
    obtain ⟨t,ht,htx,h₀⟩ := hi.exists
    apply le_of_lt (preserve (h:=fun t => D*h t) htx (hd.mono (sub ht hx)) h₀ ?_)
    exact fun y hy => ⟨hg y (sub ht hx hy),mul_nonpos_of_nonpos_of_nonneg hD (hh y (sub ht hx hy)).le⟩
  by_contra! bad
  have pos (t : ℝ) (ht : t ∈ Ioo x u) : 0 < G t := by
    have him := sub hx ⟨hx.1.trans ht.1,ht.2⟩
    apply neg_neg_iff_pos.mp
    apply preserve (G:= fun t => -G t) (h:=fun t => -(D*h t)) ht.1
      (hd.mono him) (neg_neg_of_pos bad)
    intro y hy
    exact ⟨(hg _ (him hy)).fun_neg.congr_deriv (by ring),
      (neg_neg_of_pos (mul_pos hD (hh _ (him hy)))).le⟩
  obtain ⟨t,ht,ht'⟩ := exists_between (max_lt hx.2 hz.2)
  have h₁ := (le_max_left x z).trans_lt ht
  have h₂ := (le_max_right x z).trans_lt ht
  have hh' : StrictMonoOn G (Ico t u) := by
    have hsub : Ico t u ⊆ Ioo l u := fun y hy => ⟨(hx.1.trans h₁).trans_le hy.1,hy.2⟩
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
      (fun y hy => (hg _ (hsub hy)).continuousAt.continuousWithinAt)
    intro y hy
    have hy' := interior_subset hy
    rw [(hg _ (hsub hy')).deriv]
    exact add_pos (mul_pos (hhi y ⟨h₂.trans_le hy'.1,hy'.2⟩) (pos y ⟨h₁.trans_le hy'.1,hy'.2⟩))
      (mul_pos hD (hh y (hsub hy')))
  have hle : G t ≤ U := by
    apply ge_of_tendsto hright
    filter_upwards [eventually_mem_nhdsWithin,(eventually_gt_nhds ht').filter_mono nhdsWithin_le_nhds]
      with y hy hy'
    exact hh'.monotoneOn ⟨le_rfl,ht'⟩ ⟨hy'.le,hy.2⟩ hy'.le
  exact (pos t ⟨h₁,ht'⟩).not_ge (hle.trans hU)

private def X (p : Params) (f : Branch) (y : ℝ) := (f.X y-p.A*p.t)/y
private def Z (p : Params) (f : Branch) (y : ℝ) : Plane := (X p f y, y)

private theorem zspeed (hy : 0 < y) : (p.field.eval (Z p f y)).2=f.X y := by
  rw [p.field_eval]
  simp only [Z,X,div_mul_cancel₀ _ hy.ne', Params.t, ←div_eq_mul_inv]
  ring

private theorem dx (hq : 0 < p.q) (hy : 0 < y) (hf : f.Motion p y) :
    HasDerivAt (X p f) ((p.field.eval (Z p f y)).1 / f.X y) y := by
  refine ((hf.curve.sub_const (p.A*p.t)).fun_div (hasDerivAt_id' y) hy.ne').congr_deriv ?_
  have hn := hf.moves
  rw [p.field_eval]
  unfold Z X Branch.speedD Params.h
  rw [p.R_expand hy.ne']
  unfold Params.t
  field_simp; ring

/-- The cap follows from the speed equation with two actual end
turns. No secant bound is a hypothesis. -/
theorem Pair.cap (h : Pair p f g l u b) (hq : 0 < p.q) (hv : 0 < v)
    (hr : p.R (-v)=0) (hs : p.R b=0) (hy : y ∈ Ioo l u) :
    f.X y ≤ cap p b v y := by
  have hA := h.lo.trans h.sectionL
  have hu := hA.trans h.sectionU
  have hb := hu.trans_le h.top
  have ht : 0 < p.t := by unfold Params.t; positivity
  have ha : 0 < a p b v := by unfold a; positivity
  let G := fun t => gap p b v (Z p f t)
  let d := fun t => coeff p b v (Z p f t)/f.X t
  let D := a p b v+p.k*(a p b v)^2-p.C
  let F := fun t => (t+v)*(b-t)/f.X t
  let H := fun t => gap p b v (p.xNull t,t)
  have hend (t : ℝ) (ht : 0 < t) (ht' : Tendsto f.X (𝓝[Ioo l u] t) (𝓝 0)) :
      Tendsto G (𝓝[Ioo l u] t) (𝓝 (H t)) := by
    have hi : Tendsto (fun x : ℝ => x) (𝓝[Ioo l u] t) (𝓝 t) := continuousWithinAt_id
    have he := ((ht'.sub_const (p.A*p.t)).div hi ht.ne').sub
      ((hi.const_sub (b-v)).const_mul (a p b v))
    simpa only [G,H,gap,Z,X,line,zero_sub,p.xNull_eq,neg_mul] using! he
  have hturn (t : ℝ) (ht : 0 < t) : t*H t = -ChamberAscentRows.cap p b v t := by
    have he := qgap (p:=p) hb hv (p.xNull t,t)
    rw [p.field_nullcline ht.ne'] at he
    unfold H; linarith only [he]
  have cap_pos (t : ℝ) (h₀ : 0 < t) (h₁ : t < b) : 0 < ChamberAscentRows.cap p b v t := by
    have he := sub_pos.mpr ((div_lt_one hb).mpr h₁)
    unfold ChamberAscentRows.cap; positivity
  have hleft : H l < 0 := by
    apply neg_of_mul_neg_right _ h.lo.le
    rw [hturn l h.lo]
    exact neg_neg_of_pos (cap_pos _ h.lo ((h.sectionL.trans h.sectionU).trans_le h.top))
  have hright : H u ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ hu
    rw [hturn u hu,neg_nonpos]
    have he := sub_nonneg.mpr ((div_le_one hb).mpr h.top)
    unfold ChamberAscentRows.cap; positivity
  have hlow := h.start.choose_spec.1.speed
  have hhigh : Tendsto f.X (𝓝[Ioo l u] u) (𝓝 0) := by
    rcases h.stop with hh|hh
    · exact hh.choose_spec.1.speed
    exact hh.2.1.speed
  have hG : G y ≤ 0 := by
    refine barrier (d:=d) (h:=F) (D:=D) hy ⟨h.sectionL,h.sectionU⟩ ?_ ?_ ?_
      (hend _ h.lo hlow) hleft (hend _ hu hhigh) hright ?_
    · intro t hy
      have he := velocity hb hv hr hs (Z p f t)
      have hpos := h.lo.trans hy.1
      have hh := h.rise.motion _ hy
      rw [zspeed hpos] at he
      refine ((dx hq hpos hh).fun_sub (((hasDerivAt_id' t).const_sub (b-v)).const_mul (a p b v))).congr_deriv ?_
      have hne := hh.moves
      unfold d G D F
      field_simp
      simp only [Z] at he ⊢
      linarith only [he]
    · intro t hy
      have hz := (dx hq (h.lo.trans hy.1) (h.rise.motion t hy)).continuousAt
      have hh := h.rise.motion t hy
      have he : Continuous (coeff p b v) := by unfold coeff line; fun_prop
      exact ((he.continuousAt.comp (hz.prodMk continuousAt_id)).div hh.curve.continuousAt
        hh.moves).continuousWithinAt
    · intro t ht
      exact div_pos (mul_pos (add_pos (h.lo.trans ht.1) hv)
        (sub_pos.mpr (ht.2.trans_le h.top))) (h.signs t ht).1
    · intro t hy
      have hpos := hA.trans hy.1
      have hh : 0 < f.X t := (h.signs _ ⟨h.sectionL.trans hy.1,hy.2⟩).1
      apply div_pos _ hh
      have he : 0 < 2*p.q*p.xNull t+1 := by
        rw [p.xNull_eq]
        unfold Params.t; field_simp
        linarith only [hpos,mul_pos hq (sub_pos.mpr hy.1)]
      have hx : p.xNull t < X p f t := by
        unfold X; rw [p.xNull_eq,div_lt_div_iff_of_pos_right hpos]; linarith only [hh]
      have hl : p.xNull t < line p b v t := sub_neg.mp (neg_of_mul_neg_right
        ((hturn _ hpos).trans_lt (neg_neg_of_pos (cap_pos _ hpos (hy.2.trans_le h.top)))) hpos.le)
      unfold coeff Z
      linarith only [he,hy.1,mul_pos ha hpos,mul_lt_mul_of_pos_left hx hq,mul_lt_mul_of_pos_left hl hq]
  rw [← zspeed (p:=p) (h.lo.trans hy.1), qgap hb hv]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (h.lo.trans hy.1).le hG)

open ChamberLoopBarrier ChamberAscent
variable {M m d S n : ℝ} {w : ℝ → ℝ}

/-- Only nonnegativity of the pole and the single sign switch
are needed for positivity of the mass. -/
theorem mass_positive (hw : Wall p.q p.A p.α p.β p.θ v)
    (W : Row p.q p.A w M m d S) (H : Identity p.q p.A p.α p.β p.θ M m d S)
    (hS : 0 ≤ S) (hn : p.A < n)
    (hi : ∀ y ∈ Ioc 0 n, 0 ≤ w y) (ho : ∀ y ∈ Ioi n, w y ≤ 0)
    (interval : ∃ a b, 0 ≤ a ∧ a < b ∧ b ≤ n ∧ ∀ y ∈ Ioo a b, 0 < w y) :
    0 < M := by
  obtain ⟨a,b,ha,hab,hb,hp⟩ := interval
  have hA : 0 < p.A := by linarith only [hw.A2]
  have hfirst : m ≤ n*M := by
    rw [←W.ave.2,←W.nrm.2,←integral_const_mul]
    apply setIntegral_mono_on W.ave.1 (W.nrm.1.const_mul _) measurableSet_Ioi
    intro y hy
    rw [first,mul_comm n]
    rcases le_or_gt y n with hh|hh
    · exact mul_le_mul_of_nonneg_left hh (mul_nonneg (rpos hy).le (hi _ ⟨hy,hh⟩))
    exact mul_le_mul_of_nonpos_left hh.le (mul_nonpos_of_nonneg_of_nonpos (rpos hy).le (ho _ hh))
  obtain ⟨hd,hdA,hv,_⟩ := hw.coeff
  obtain ⟨hI,hJ⟩ := W.lever hw.small
  have hP (y : ℝ) (hy : y ∈ Ioi 0) : 0 < linear v y := add_pos hy hw.vpos
  have he := single hI.1 hJ.1 hw.variational hP hi ho ha hab hb hp
  rw [hI.2,hJ.2] at he
  have hf := mul_pos hw.b0 hd
  have hz := sub_pos.mpr ((mul_lt_mul_of_pos_left (hw.variational hA (hA.trans hn) hn) hf).trans hw.exceeds)
  by_contra! bad
  have hm : m+v*M ≤ 0 := by linarith only [hfirst,mul_nonpos_of_nonneg_of_nonpos (add_pos (hA.trans hn) hw.vpos).le bad]
  have hh := mul_nonpos_of_nonneg_of_nonpos hv.le bad
  have hp : 0 ≤ p.α*dA p.q p.A*(S-Kv p.q p.A v*M) :=
    mul_nonneg (mul_pos hw.a0 hdA).le (by linarith only [hS,hh])
  linarith only [hw.balance H,hp,mul_lt_mul_of_pos_left he hf,mul_nonpos_of_nonneg_of_nonpos hz.le hm]

namespace Pair
variable (h : Pair p f g l u b)
include h

theorem hdE (hy : y ∈ Ioo l u) :
    HasDerivAt (E f g) (-p.h y*(f.H y/f.X y - g.H y/g.X y)) y := by
  refine ((h.rise.motion _ hy).adjoint.fun_sub (h.fall.motion _ hy).adjoint).congr_deriv ?_
  unfold Branch.weightD
  ring

theorem positive_rate (hy : y ∈ Ioo l u) : 0 < f.H y/f.X y-g.H y/g.X y := by
  obtain ⟨hx,hy,hf,hg⟩ := h.signs y hy
  linarith only [div_pos hf hx,div_neg_of_pos_of_neg hg hy]

theorem outside (hy : y ∉ Ioo l u) : E f g y=0 := by
  simp [E,h.rise.outside _ hy,h.fall.outside _ hy]

theorem start_E : Tendsto (E f g) (𝓝[Ioo l u] l) (𝓝 0) := by
  obtain ⟨x,h₀,h₁⟩ := h.start
  simpa only [sub_self] using! h₀.common.sub h₁.common

theorem ordering : StrictMonoOn (E f g) (Ioc l p.A) ∧ StrictAntiOn (E f g) (Ico p.A u) := by
  have hin : StrictMonoOn (E f g) (Ioc l p.A) := by
    have hsub : Ioc l p.A ⊆ Ioo l u := fun _ ht => ⟨ht.1,ht.2.trans_lt h.sectionU⟩
    apply strictMonoOn_of_deriv_pos (convex_Ioc _ _) (fun t ht => (h.hdE (hsub ht)).continuousAt.continuousWithinAt)
    rw [interior_Ioc]
    intro t ht
    have hi := hsub (Ioo_subset_Ioc_self ht)
    have hh := h.lo.trans ht.1
    rw [(h.hdE hi).deriv]
    apply mul_pos _ (h.positive_rate hi)
    exact neg_pos.mpr (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr ht.2) (by positivity)) hh)
  have hout : StrictAntiOn (E f g) (Ico p.A u) := by
    have hsub : Ico p.A u ⊆ Ioo l u := fun _ ht => ⟨h.sectionL.trans_le ht.1,ht.2⟩
    apply strictAntiOn_of_deriv_neg (convex_Ico _ _) (fun t ht => (h.hdE (hsub ht)).continuousAt.continuousWithinAt)
    rw [interior_Ico]
    intro t ht
    have hi := hsub (Ioo_subset_Ico_self ht)
    have hh := h.lo.trans hi.1
    rw [(h.hdE hi).deriv]
    apply mul_neg_of_neg_of_pos _ (h.positive_rate hi)
    exact neg_neg_of_pos (div_pos (mul_pos (sub_pos.mpr ht.1) (by positivity)) hh)
  exact ⟨hin,hout⟩

private theorem maximum (y : ℝ) : E f g y ≤ E f g p.A := by
  obtain ⟨hin,hout⟩ := h.ordering
  by_cases hi : y ∈ Ioo l u
  · rcases le_total y p.A with hl | hu
    · exact hin.monotoneOn ⟨hi.1,hl⟩ ⟨h.sectionL,le_rfl⟩ hl
    exact hout.antitoneOn ⟨le_rfl,h.sectionU⟩ ⟨hu,hi.2⟩ hu
  rw [h.outside hi]
  have : (𝓝[Ioo l u] l).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT (h.sectionL.trans h.sectionU)]; infer_instance
  apply le_of_tendsto h.start_E
  filter_upwards [eventually_mem_nhdsWithin,(eventually_lt_nhds h.sectionL).filter_mono nhdsWithin_le_nhds]
    with t ht ht'
  exact hin.monotoneOn ⟨ht.1,ht'.le⟩ ⟨h.sectionL,le_rfl⟩ ht'.le

theorem pole_nonneg (hq : 0 < p.q) (hq' : p.q < 1/2) (W : Row p.q p.A (E f g) M m d S) :
    0 ≤ S := by
  rw [←neg_nonpos,←W.reg.2]
  apply setIntegral_nonpos measurableSet_Ioi
  intro t ht
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (rpos ht).le (kpos hq hq' (h.lo.trans h.sectionL) ht))
    (sub_nonpos.mpr (h.maximum t))

end Pair

/-- The outer root is simple once the collision wall is present.
This also verifies the nondegeneracy needed at a possible saddle
endpoint. -/
theorem root_slope (hw : Wall p.q p.A p.α p.β p.θ v)
    (hC : 0 < p.C) (hb : p.A < b) (hz : p.R b=0) : 0 < deriv p.R b := by
  have hA : 0 < p.A := by linarith only [hw.A2]
  have hq := hw.q0
  have ht : 0 < p.t := by unfold Params.t; positivity
  have h₀ := hA.trans hb
  have ha : p.R p.A < 0 := by
    have h := hw.a0
    unfold Params.α at h
    rw [div_pos_iff_of_pos_right (by positivity)] at h
    exact neg_pos.mp h
  have he : deriv p.R b-(p.R b-p.R p.A)/(b-p.A) =
      (b-p.A)*(p.C+(p.A-1)*p.t/b^2+p.q*p.t^2*(b+2*p.A)/b^3) := by
    rw [(Confinement.slope_deriv p h₀.ne').deriv,p.R_expand h₀.ne',p.R_expand hA.ne']
    unfold Confinement.slope Confinement.c₁ Confinement.c₂
    field_simp [(sub_pos.mpr hb).ne']
    ring
  have h₁ : 0 < p.A-1 := by linarith only [hw.A2]
  have h₂ := sub_pos.mpr hb
  have hh : 0 < deriv p.R b-(p.R b-p.R p.A)/(b-p.A) := by rw [he]; positivity
  exact (div_pos (sub_pos.mpr (ha.trans_eq hz.symm)) h₂).trans (sub_pos.mp hh)

private def L (p : Params) (b v y : ℝ) :=
  B p.q p.A y-B p.q p.A b-K p v*(U p y-U p b)
private def J (p : Params) (w : ℝ → ℝ) (b v y : ℝ) :=
  B p.q p.A y*w p.A-L p b v y*w y
private def target (p : Params) (w : ℝ → ℝ) (v y : ℝ) :=
  ChamberLoopBarrier.pole p.q p.A w y+K p v*ChamberLoopBarrier.mass p.q w y
private theorem DL (hy : 0 < y) (ha : y ≠ p.A) :
    HasDerivAt (L p b v)
      (- (r p.q y*ChamberLoopBarrier.K p.q p.A y)+2*p.q*K p v*r p.q y) y := by
  refine (((bderiv hy ha).sub_const (B p.q p.A b)).fun_sub
    (((DU (p:=p) hy).sub_const (U p b)).const_mul (K p v))).congr_deriv ?_
  ring

private theorem Lh (hy : 0 < y) (ha : y ≠ p.A) :
    L p b v y*p.h y =
      U p y*(1+y)-B p.q p.A b*p.h y-K p v*p.h y*(U p y-U p b) := by
  have he : B p.q p.A y*p.h y=U p y*(1+y) := by
    unfold B Params.h U
    rw [show 1-2*p.q= -(2*p.q)+1 by ring,Real.rpow_add_one hy.ne']
    field_simp [sub_ne_zero.mpr ha]
  unfold L; linarith only [he]

namespace Pair
variable (h : Pair p f g l u b)
include h

private theorem DJ (hy : y ∈ Ioo l u) (ha : y ≠ p.A) :
    HasDerivAt (J p (E f g) b v)
      (ChamberLoopBarrier.pole p.q p.A (E f g) y -
        2*p.q*K p v*ChamberLoopBarrier.mass p.q (E f g) y +
        L p b v y*p.h y*(f.H y/f.X y-g.H y/g.X y)) y := by
  have hy0 := h.lo.trans hy.1
  refine (((bderiv hy0 ha).mul_const (E f g p.A)).fun_sub
    ((DL (b:=b) (v:=v) hy0 ha).fun_mul (h.hdE hy))).congr_deriv ?_
  unfold ChamberLoopBarrier.pole ChamberLoopBarrier.mass
  ring

private theorem derivative (hq : 0 < p.q) (hA : 1 < p.A) (hv : 0 < v)
    (hr : p.R (-v)=0) (hs : p.R b=0) (hy : y ∈ Ioo l u) (ha : y ≠ p.A) :
    target p (E f g) v y < deriv (J p (E f g) b v) y := by
  have hy0 := h.lo.trans hy.1
  obtain ⟨hf,hg,hf',hg'⟩ := h.signs _ hy
  have hUy : y ∈ Ioo 0 b := ⟨hy0,hy.2.trans_le h.top⟩
  have hc := h.cap hq hv hr hs hy
  let w := (1+2*p.q)*K p v*r p.q y
  let L₀ := L p b v y*p.h y
  have hb {s : ℝ} (hs : s ≤ ChamberAscentRows.cap p b v y) : w*s<L₀ := by
    rw [show L₀ = L p b v y*p.h y from rfl,Lh hy0 ha]
    exact pointwise hq hA (h.sectionU.trans_le h.top) hv hUy hs
  have h1 := (lt_div_iff₀ hf).mpr (hb hc)
  have h2 := (div_lt_iff_of_neg hg).mpr (hb (hg.le.trans (hf.le.trans hc)))
  rw [(h.DJ hy ha).deriv]
  unfold w L₀ at h1 h2
  unfold target ChamberLoopBarrier.mass E
  have hh1 := mul_lt_mul_of_pos_right h1 hf'
  have hh2 := mul_lt_mul_of_pos_right h2 hg'
  simp only [div_eq_mul_inv] at hh1 hh2 ⊢
  linarith only [hh1,hh2]

private theorem center : ContinuousAt (J p (E f g) b v) p.A := by
  have he : HasDerivAt (E f g) 0 p.A := by
    simpa only [Params.h,sub_self,zero_mul,zero_div,neg_zero] using
      h.hdE ⟨h.sectionL,h.sectionU⟩
  have eq : J p (E f g) b v = fun y =>
      (B p.q p.A b+K p v*(U p y-U p b))*E f g y-
        y^(1-2*p.q)*dslope (E f g) p.A y := by
    funext y
    rcases eq_or_ne y p.A with hh | hh
    · subst y
      simp only [J,L,dslope_same,he.deriv,mul_zero,sub_zero]
      ring
    rw [dslope_of_ne _ hh,slope_def_field,J,L]
    unfold B
    ring
  rw [eq]
  have h₀ := h.lo.trans h.sectionL
  exact ((continuousAt_const.add (continuousAt_const.mul
    ((DU h₀).continuousAt.sub continuousAt_const))).mul he.continuousAt).sub
    ((Real.continuousAt_rpow_const _ _ (Or.inl h₀.ne')).mul
      (continuousAt_dslope_same.mpr he.differentiableAt))

private theorem end_value {e : ℝ} (he : 0 < e) (ha : e ≠ p.A) (hout : e ∉ Ioo l u)
    (hz : Tendsto (fun y => L p b v y*E f g y) (𝓝[Ioo l u] e) (𝓝 0)) :
    ContinuousAt (J p (E f g) b v) e := by
  have hc : ContinuousAt (fun y => B p.q p.A y*E f g p.A) e :=
    (bderiv he ha).continuousAt.mul continuousAt_const
  have heq (y : ℝ) (hy : y ∉ Ioo l u) : J p (E f g) b v y=B p.q p.A y*E f g p.A := by
    rw [J,h.outside hy,mul_zero,sub_zero]
  have hi : ContinuousWithinAt (J p (E f g) b v) (Ioo l u) e := by
    unfold ContinuousWithinAt
    rw [heq e hout]
    simpa only [sub_zero] using! (hc.tendsto.mono_left nhdsWithin_le_nhds).sub hz
  have hx : ContinuousWithinAt (J p (E f g) b v) (Ioo l u)ᶜ e :=
    hc.continuousWithinAt.congr_of_mem (fun _ hy => heq _ hy) hout
  simpa only [union_compl_self,continuousWithinAt_univ] using hi.union hx
end Pair

private theorem saddle_limit {w : ℝ → ℝ} (hb : 0 < b) (ha : b ≠ p.A)
    (hr : p.R b = 0) (hd : deriv p.R b ≠ 0)
    (hu : Tendsto (fun y => p.R y*w y) (𝓝[Ioo l b] b) (𝓝 0)) :
    Tendsto (fun y => L p b v y*w y) (𝓝[Ioo l b] b) (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ => x) (𝓝[Ioo l b] b) (𝓝 b) := continuousWithinAt_id
  have h₁ := (continuousAt_dslope_same.mpr (DL (v:=v) (b:=b) hb ha).differentiableAt).tendsto.comp hi
  have h₂ := (continuousAt_dslope_same.mpr (Confinement.slope_deriv p hb.ne').differentiableAt).tendsto.comp hi
  have hne : dslope p.R b b ≠ 0 := by simpa only [dslope_same] using hd
  have H := (h₁.div h₂ hne).mul hu
  simp only [mul_zero,Function.comp_def] at H
  apply H.congr'
  filter_upwards [eventually_mem_nhdsWithin,h₂.eventually (eventually_ne_nhds hne)] with t ht hh
  have h₀ : L p b v b=0 := by simp [L]
  change dslope p.R b t ≠ 0 at hh
  rw [dslope_of_ne _ ht.2.ne,slope_def_field,hr,sub_zero] at hh
  have hy : p.R t ≠ 0 := by intro he; simp [he] at hh
  change dslope (L p b v) b t / dslope p.R b t * (p.R t*w t) = _
  rw [dslope_of_ne _ ht.2.ne,dslope_of_ne _ ht.2.ne,slope_def_field,slope_def_field,hr,h₀]
  field_simp [sub_ne_zero.mpr ht.2.ne]
  ring

namespace Pair
variable (h : Pair p f g l u b)
include h

private theorem continuity (hq' : p.q < 1/2) (hr : p.R b=0) (hd : deriv p.R b≠0) :
    ContinuousOn (J p (E f g) b v) (Ici 0) := by
  have hA := h.lo.trans h.sectionL
  have hu := hA.trans h.sectionU
  have hlow : ContinuousAt (J p (E f g) b v) l := by
    apply h.end_value h.lo h.sectionL.ne (by simp)
    have he := ((DL (v:=v) (b:=b) h.lo h.sectionL.ne).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul h.start_E
    simpa only [mul_zero] using! he
  have hhigh : ContinuousAt (J p (E f g) b v) u := by
    apply h.end_value hu h.sectionU.ne' (by simp)
    rcases h.stop with ⟨s,h₀,h₁⟩ | ⟨hb,h₀,h₁⟩
    · have he := ((DL (v:=v) (b:=b) hu h.sectionU.ne').continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
        (h₀.common.sub h₁.common)
      simpa only [sub_self,mul_zero] using! he
    subst b
    apply saddle_limit hu h.sectionU.ne' hr hd
    simpa only [sub_self, E, mul_sub] using! h₀.force.sub h₁.force
  intro y hy
  apply ContinuousAt.continuousWithinAt
  rcases eq_or_ne y p.A with rfl|ha
  · exact h.center
  rcases eq_or_ne y l with rfl|hl
  · exact hlow
  rcases eq_or_ne y u with rfl|hh
  · exact hhigh
  by_cases hinside : y ∈ Ioo l u
  · exact (h.DJ hinside ha).continuousAt
  have hb : ContinuousAt (B p.q p.A) y := by
    rcases eq_or_lt_of_le (show 0 ≤ y from hy) with rfl|hy
    · exact (bzero hA hq').2
    exact (bderiv hy ha).continuousAt
  apply (hb.mul (continuousAt_const (y:=E f g p.A))).congr_of_eventuallyEq
  have hx : y ∉ Icc l u := fun h' => hinside ⟨lt_of_le_of_ne h'.1 hl.symm,lt_of_le_of_ne h'.2 hh⟩
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with t ht
  simp only [J,h.outside (fun hy => ht (Ioo_subset_Icc_self hy)),mul_zero,sub_zero,Pi.mul_apply]

end Pair

private theorem compare {a b : ℝ} {F G : ℝ → ℝ} (h : a < b)
    (hf : ContinuousOn F (Icc a b)) (hi : IntegrableOn G (Ioc a b))
    (hd : ∀ x ∈ Ioo a b, DifferentiableAt ℝ F x ∧ ContinuousAt G x ∧ G x < deriv F x) :
    (∫ x in Ioc a b, G x) < F b-F a := by
  let T (y : ℝ) := ∫ x in a..y, G x
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le h.le).mpr hi
  have hc : ContinuousOn T (Icc a b) := by
    rw [←uIcc_of_le h.le]
    exact intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  have hc' : ContinuousOn G (Ioo a b) := fun x hx => (hd x hx).2.1.continuousWithinAt
  have hm : StrictMonoOn (fun y => F y-T y) (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hf.sub hc)
    rw [interior_Icc]
    intro t ht
    have ht' : t ∈ uIcc a b := by rw [uIcc_of_le h.le]; exact Ioo_subset_Icc_self ht
    have hT : HasDerivAt T (G t) t := intervalIntegral.integral_hasDerivAt_right
      (hint.mono_set (uIcc_subset_uIcc_left ht')) (hc'.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hd t ht).2.1
    change 0 < deriv (fun y => F y - T y) t
    rw [((hd t ht).1.hasDerivAt.fun_sub hT).deriv]
    exact sub_pos.mpr (hd t ht).2.2
  have HH := hm ⟨le_rfl,h.le⟩ ⟨h.le,le_rfl⟩ h
  dsimp only [T] at HH
  rw [intervalIntegral.integral_same,intervalIntegral.integral_of_le h.le] at HH
  linarith only [HH]

namespace Pair
variable (h : Pair p f g l u b)
include h

private theorem target_cont (hy : y ∈ Ioo l u) (ha : y ≠ p.A) :
    ContinuousAt (target p (E f g) v) y := by
  have hc := (h.hdE hy).continuousAt
  have hy' := h.lo.trans hy.1
  have hr : ContinuousAt (r p.q) y := (DU (p:=p) hy').continuousAt.div continuousAt_id hy'.ne'
  have hk : ContinuousAt (ChamberLoopBarrier.K p.q p.A) y := by
    unfold ChamberLoopBarrier.K
    fun_prop (disch := exact pow_ne_zero _ (sub_ne_zero.mpr ha))
  exact ((hr.mul hk).mul (hc.sub continuousAt_const)).add (continuousAt_const.mul (hr.mul hc))

/-- The regularized pole and mass in arbitrary normalization.
The analytic limits at a saddle use only end conditions already
needed for the first pressure moment. -/
theorem pole_bound (hq : 0 < p.q) (hq' : p.q < 1/2) (hA : 1 < p.A)
    (hv : 0 < v) (hr : p.R (-v)=0) (hs : p.R b=0) (hd : deriv p.R b≠0)
    (W : Row p.q p.A (E f g) M m d S) : K p v*M < S := by
  let F := J p (E f g) b v
  let G := target p (E f g) v
  have hA₀ := h.lo.trans h.sectionL
  have hcont : ContinuousOn F (Ici 0) := h.continuity hq' hs hd
  have hnorm := W.nrm.1.const_mul (K p v)
  have hint : IntegrableOn G (Ioi 0) := W.reg.1.add hnorm
  have hval : (∫ y in Ioi 0, G y) = -S+K p v*M := by
    unfold G target
    rw [integral_add W.reg.1 hnorm,integral_const_mul,W.reg.2,W.nrm.2]
  have hpiece {t s : ℝ} (ht : 0 ≤ t) (hts : t < s) (him : Ioo t s ⊆ Ioo l u)
      (ha : p.A ∉ Ioo t s) : (∫ y in Ioc t s, G y) < F s-F t := by
    apply compare hts (hcont.mono (fun _ h => ht.trans h.1))
      (hint.mono_set (fun _ h => ht.trans_lt h.1))
    intro y hy
    have hi := him hy
    have hne : y ≠ p.A := fun he => ha (he ▸ hy)
    exact ⟨(h.DJ hi hne).differentiableAt,h.target_cont hi hne,h.derivative hq hA hv hr hs hi hne⟩
  have hl := hpiece h.lo.le h.sectionL (fun _ hy => ⟨hy.1,hy.2.trans h.sectionU⟩) (by simp)
  have hu := hpiece hA₀.le h.sectionU (fun _ hy => ⟨h.sectionL.trans hy.1,hy.2⟩) (by simp)
  have h₀ (y : ℝ) (hy : y ∉ Ioo l u) :
      F y=B p.q p.A y*E f g p.A ∧ G y=r p.q y*ChamberLoopBarrier.K p.q p.A y*(-E f g p.A) := by
    simp only [F,G,J,target,pole,ChamberLoopBarrier.mass,h.outside hy,mul_zero,sub_zero,add_zero,zero_sub,and_self]
  have heq0 : F 0=0 := by
    rw [(h₀ _ (fun hh => h.lo.asymm hh.1)).1,(bzero hA₀ hq').1,zero_mul]
  have hlo : (∫ y in Ioc 0 l, G y) = F l := by
    rw [←intervalIntegral.integral_of_le h.lo.le,show F l = F l-F 0 by rw [heq0,sub_zero]]
    apply integral_eq_of_hasDerivAt_off_countable_of_le F G h.lo.le countable_empty
    · exact hcont.mono Icc_subset_Ici_self
    · intro y hy
      have he : F =ᶠ[𝓝 y] fun t => B p.q p.A t*E f g p.A := by
        filter_upwards [eventually_lt_nhds hy.1.2] with t ht
        exact (h₀ t (fun h => ht.asymm h.1)).1
      rw [(h₀ _ (fun h => hy.1.2.asymm h.1)).2]
      refine (((bderiv hy.1.1 (hy.1.2.trans h.sectionL).ne).mul_const (E f g p.A)).congr_of_eventuallyEq he).congr_deriv ?_
      ring
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h.lo.le).mpr (hint.mono_set (fun _ h => h.1))
  have hhi : (∫ y in Ioi u, G y) = -F u := by
    have he : (∫ y in Ioi u, G y) = ∫ y in Ioi u, r p.q y*ChamberLoopBarrier.K p.q p.A y*(-E f g p.A) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      exact fun y hy => (h₀ _ (fun h => h.2.asymm hy)).2
    rw [he,integral_mul_const,(tail hq hA₀ h.sectionU).2,(h₀ _ (by simp)).1]
    ring
  rw [split h.lo.le hint,split h.sectionL.le (hint.mono_set (Ioi_subset_Ioi h.lo.le)),
      split h.sectionU.le (hint.mono_set (Ioi_subset_Ioi hA₀.le)),hlo,hhi] at hval
  linarith only [hval,hl,hu]

end Pair

namespace Pair
variable (h : Pair p f g l u b)
include h

theorem orbit_pos (hu : u < b) (hy : y ∈ Ioo l u) : 0 < E f g y := by
  obtain ⟨hin,hout⟩ := h.ordering
  rcases le_total y p.A with hl|hh
  · obtain ⟨t,ht,ht'⟩ := exists_between hy.1
    apply lt_of_le_of_lt _ (hin ⟨ht,ht'.le.trans hl⟩ ⟨hy.1,hl⟩ ht')
    have : (𝓝[Ioo l u] l).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT (h.sectionL.trans h.sectionU)]; infer_instance
    apply le_of_tendsto h.start_E
    filter_upwards [eventually_mem_nhdsWithin,(eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds]
      with s hs hst
    exact hin.monotoneOn ⟨hs.1,(hst.trans ht').le.trans hl⟩ ⟨ht,ht'.le.trans hl⟩ hst.le
  obtain ⟨t,ht,ht'⟩ := exists_between hy.2
  apply lt_of_le_of_lt _ (hout ⟨hh,hy.2⟩ ⟨hh.trans ht.le,ht'⟩ ht)
  have : (𝓝[Ioo l u] u).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT (h.sectionL.trans h.sectionU)]; infer_instance
  have htop : Tendsto (E f g) (𝓝[Ioo l u] u) (𝓝 0) := by
    obtain ⟨x,h₀,h₁⟩ := h.stop.resolve_right (fun h => hu.ne h.1)
    simpa only [sub_self] using! h₀.common.sub h₁.common
  apply le_of_tendsto htop
  filter_upwards [eventually_mem_nhdsWithin,(eventually_gt_nhds ht').filter_mono nhdsWithin_le_nhds]
    with s hs hst
  exact hout.antitoneOn ⟨hh.trans ht.le,ht'⟩ ⟨hh.trans (ht.trans hst).le,hs.2⟩ hst.le

private theorem orbit_weight (hu : u < b) (W : Row p.q p.A (E f g) M m d S) : 0 < M ∧ 0 < m := by
  have hs (y : ℝ) (hy : y ∈ Ioo l u) : 0 < ChamberLoopBarrier.mass p.q (E f g) y :=
    mul_pos (rpos (h.lo.trans hy.1)) (h.orbit_pos hu hy)
  have ht (y : ℝ) (hy : y ∈ Ioi 0) : 0 ≤ ChamberLoopBarrier.mass p.q (E f g) y := by
    by_cases ha : y ∈ Ioo l u
    · exact (hs _ ha).le
    simp [ChamberLoopBarrier.mass,h.outside ha]
  rw [←W.nrm.2,←W.ave.2]
  exact ⟨pos_integral W.nrm.1 ht h.lo.le (h.sectionL.trans h.sectionU) hs,
    pos_integral W.ave.1 (fun y hy => mul_nonneg (ht _ hy) hy.le) h.lo.le (h.sectionL.trans h.sectionU)
      (fun y hy => mul_pos (hs _ hy) (h.lo.trans hy.1))⟩

theorem identity (hp : ChamberCollision.Basic p) (hq : p.q < 1/2)
    (W : Row p.q p.A (E f g) M m d S) : Identity p.q p.A p.α p.β p.θ M m d S := by
  have he : End p f g l u u := by
    rcases h.stop with h|h
    · exact Or.inl h
    exact Or.inr h.2
  exact first_moment hp (joined_finite hp hq h.lo h.sectionL h.sectionU h.rise h.fall (Or.inl h.start) he) W

/-- Signed loop with a single terminal switch. No normalization,
positive mass or pole inequality is an input. -/
theorem loop (hw : Wall p.q p.A p.α p.β p.θ v) (hC : 0 < p.C)
    (hr : p.R (-v)=0) (hs : p.R b=0)
    (W : Row p.q p.A (E f g) M m d S)
    (hn : p.A < n)
    (hi : ∀ y ∈ Ioc 0 n, 0 ≤ E f g y) (ho : ∀ y ∈ Ioi n, E f g y ≤ 0)
    (interval : ∃ a b, 0 ≤ a ∧ a < b ∧ b ≤ n ∧ ∀ y ∈ Ioo a b, 0 < E f g y) :
    0 < M ∧ Kv p.q p.A v*M < S ∧ Identity p.q p.A p.α p.β p.θ M m d S := by
  have hq : p.q < 1/2 := by linarith only [hw.q1]
  have hA : 1 < p.A := by linarith only [hw.A2]
  have hp : ChamberCollision.Basic p := ⟨zero_lt_one.trans hA,hw.q0,by linarith only [hw.q1]⟩
  have H := h.identity hp hq W
  have hm := mass_positive hw W H (h.pole_nonneg hw.q0 hq W) hn hi ho interval
  have hd := root_slope hw hC (h.sectionU.trans_le h.top) hs
  have hS := h.pole_bound hw.q0 hq hA hw.vpos hr hs hd.ne' W
  exact ⟨hm,(mul_lt_mul_of_pos_right (gap_K hw.q0 hp.apos hw.vpos) hm).trans hS,H⟩

/-- An enclosed neutral orbit. Its first moment, total
mass and pole comparison all follow from the two turns. -/
theorem orbit (hw : Wall p.q p.A p.α p.β p.θ v) (hC : 0 < p.C)
    (hr : p.R (-v)=0) (hs : p.R b=0) (hu : u < b)
    (W : Row p.q p.A (E f g) M m d S) :
    0 < M ∧ 0 < m ∧ Kv p.q p.A v*M < S ∧ Identity p.q p.A p.α p.β p.θ M m d S := by
  have hq : p.q < 1/2 := by linarith only [hw.q1]
  have hA : 1 < p.A := by linarith only [hw.A2]
  have hp : ChamberCollision.Basic p := ⟨zero_lt_one.trans hA,hw.q0,by linarith only [hw.q1]⟩
  obtain ⟨hm,hh⟩ := h.orbit_weight hu W
  have hd := root_slope hw hC (h.sectionU.trans_le h.top) hs
  have hS := h.pole_bound hw.q0 hq hA hw.vpos hr hs hd.ne' W
  exact ⟨hm,hh,(mul_lt_mul_of_pos_right (gap_K hw.q0 hp.apos hw.vpos) hm).trans hS,h.identity hp hq W⟩

end Pair

#print axioms Pair.cap
#print axioms Pair.pole_bound
#print axioms Pair.orbit
#print axioms Pair.loop

end
end ChamberAscentRows
