/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Local copy of ChamberResponse.lean from the manuscript archive.
   Only imports have been renamed. -/
/- A regular adjoint primitive for the Y deformation of the
   quadratic field. The derivative of an actual splitting, or of
   a return with respect to a parameter, is a separate question. -/
import StrandRefPressureIntegral261

noncomputable section
open Set Filter MeasureTheory FourCycles ChamberCollision ChamberLoopBarrier
open ChamberAscent ChamberPressure
open scoped Topology
namespace ChamberResponse
variable {p : Params} {y q A l u v j : ℝ} {f g : Branch}

def xpos (p : Params) (X y : ℝ) := (X-p.A*p.t)/y
def fieldx (p : Params) (x y : ℝ) := (p.field.eval (x,y)).1
def dirx (p : Params) (x y : ℝ) := -p.q*x+(1-2*p.q)*p.C*y
def diry (p : Params) := (1+p.q)*p.t
def ell (p : Params) := ((1+p.q)*p.t^2-p.j)/p.A
def b (p : Params) := 2*p.q*ell p-diry p
def w (p : Params) := (1+p.A)*p.α/p.A
def t (p : Params) := (1+p.A)/(p.A*dA p.q p.A)
def poly (p : Params) (x y : ℝ) :=
  x*y+p.C*y^2+p.q*p.t*x+ell p*y+(1+p.q)*p.t^2

theorem scale_action (hp : Basic p) (hA : 1 < p.A) : t p*scale p=w p := by
  have hq := hp.qpos
  have hk := sub_pos.mpr hp.qhi
  have ha : 0 < dA p.q p.A := by
    unfold dA
    rw [sub_pos,div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hq,hA,sq_pos_of_pos hq,mul_pos hq (sub_pos.mpr hA),
      mul_pos (sq_pos_of_pos hq) hp.apos]
  rw [scale_eq hp]
  unfold t w
  field_simp

theorem field_identity (hp : Basic p) (x y : ℝ) :
    let P := fieldx p x y
    let Q := ChamberCollision.Q p (x,y)
    Q*dirx p x y-P*diry p =
     P*(y+p.q*p.t)+Q*(x+2*p.C*y+ell p)
       -((1+2*p.q)*x+1-p.A+y)*poly p x y+b p*Q+w p*y*(1+y) := by
  have hA := hp.apos
  have hq := hp.qpos
  dsimp only
  unfold fieldx ChamberCollision.Q poly w b ell dirx diry Params.α
  rw [p.field_eval,p.R_expand hA.ne']
  unfold Params.t
  field_simp; ring

theorem xpos_motion (hp : Basic p) (hy : 0 < y) (hm : f.Motion p y) :
    HasDerivAt (fun y => xpos p (f.X y) y) (fieldx p (xpos p (f.X y) y) y/f.X y) y := by
  have hq := hp.qpos
  have hn := hm.moves
  refine (((hm.curve.sub_const (p.A*p.t)).fun_div (hasDerivAt_id' y) hy.ne')).congr_deriv ?_
  unfold Branch.speedD fieldx xpos
  rw [p.field_eval,p.R_expand hy.ne']
  unfold Params.t Params.h
  field_simp; ring

/-- First variation under Y in vertical graph coordinates. -/
def action (p : Params) (f : Branch) (y : ℝ) :=
  let x := xpos p (f.X y) y
  r p.q y*f.H y*(dirx p x y-diry p*fieldx p x y/f.X y)

def correction (p : Params) (f : Branch) (y : ℝ) :=
  r p.q y*f.H y*poly p (xpos p (f.X y) y) y-t p*f.Z p y

def equivalent (p : Params) (y : ℝ) := b p+t p*amount p y

theorem dpoly (hp : Basic p) (hy : 0 < y) (hm : f.Motion p y) :
    HasDerivAt (fun y => poly p (xpos p (f.X y) y) y)
      ((y+p.q*p.t)*fieldx p (xpos p (f.X y) y) y/f.X y +
        xpos p (f.X y) y+2*p.C*y+ell p) y := by
  let H := xpos_motion hp hy hm
  let G := hasDerivAt_id' y
  let J := (H.fun_mul G).fun_add ((G.fun_pow 2).const_mul p.C)
  let L := (J.fun_add (H.const_mul (p.q*p.t))).fun_add (G.const_mul (ell p))
  refine (L.add_const ((1+p.q)*p.t^2)).congr_deriv ?_
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one];ring


theorem regular_variation (hp : Basic p) (hA : 1 < p.A)
    (hy : 0 < y) (hm : f.Motion p y) :
    HasDerivAt (correction p f)
      (action p f y-equivalent p y*r p.q y*f.H y) y := by
  let x := xpos p (f.X y) y
  have hq := hp.qpos
  have hn := hm.moves
  have he : ChamberCollision.Q p (x,y)=f.X y := by
    unfold ChamberCollision.Q x xpos
    field_simp; ring
  have hd : (1+2*p.q)*x+1-p.A+y = (1+2*p.q)*(f.X y)/y+p.h y := by
    unfold x xpos Params.t Params.h
    field_simp;ring
  have ha := field_identity hp x y
  dsimp only at ha
  rw [he,hd,←scale_action hp hA] at ha
  have hW := (dr (q := p.q) hy).fun_mul hm.adjoint
  have he₁ := hW.fun_mul (dpoly hp hy hm)
  have he₂ := (f.force hp hy hm).const_mul (t p)
  refine (he₁.fun_sub he₂).congr_deriv ?_
  unfold Branch.weightD action equivalent
  dsimp only [x] at ha
  field_simp at ha ⊢
  linear_combination -r p.q y*f.H y*ha

def lower (p : Params) (y : ℝ) :=
  (1+y-t p*y*ChamberCollision.d p.q p.A y)/p.h y

theorem vertex (hp : Basic p) (hA : 1 < p.A) (hy : 0 < y) (hn : y ≠ p.A) :
    correction p f y = r p.q y*((f.X y*f.H y)*
      (1+p.q*p.t/y-t p*ChamberCollision.d p.q p.A y+t p*f.X y/y) +
      lower p y*(p.R y*f.H y)) := by
  have hq := hp.qpos
  have hd : p.h y ≠ 0 := div_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr hn) (by positivity)) hy.ne'
  have hz : ChamberCollision.Q p (p.xNull y,y)=0 := by
    rw [←Q_eq,p.field_nullcline hy.ne']
  have ht : (1+2*p.q)*p.xNull y+1-p.A+y=p.h y := by
    unfold Params.h Params.xNull
    field_simp;ring
  have hj : p.q*p.t+diry p=1 := by
    unfold diry Params.t;field_simp;ring
  have ha := field_identity hp (p.xNull y) y
  dsimp only at ha
  rw [hz,ht,show fieldx p (p.xNull y) y=p.R y by rw [fieldx,p.field_nullcline hy.ne'],
    ←scale_action hp hA] at ha
  have hx : poly p (xpos p (f.X y) y) y=
      poly p (p.xNull y) y+(1+p.q*p.t/y)*f.X y := by
    unfold poly xpos Params.xNull Params.t
    field_simp;ring
  unfold correction Branch.Z lower
  rw [hx]
  have he := DU₀ hp hy
  field_simp
  linear_combination r p.q y*f.H y*y*(ha+t p*he+p.R y*hj)


private theorem analytic (hy : 0 < y) : AnalyticAt ℝ p.R y := by
  let G (s : ℝ) := p.C*s^2+p.e*s+p.j-p.A*p.t +
    (p.A-1)*p.A*p.t/s+p.q*p.A^2*p.t^2/s^2
  have hg : AnalyticAt ℝ G y := by
    unfold G
    fun_prop (disch := positivity)
  apply hg.congr
  filter_upwards [eventually_gt_nhds hy] with x hx
  exact (p.R_expand hx.ne').symm

private theorem either (hy : 0 < y) :
    ∃ z : Bool, ∀ᶠ x in 𝓝[≠] y, (p.R x=0 ↔ z=true) := by
  rcases (analytic (p := p) hy).eventually_eq_zero_or_eventually_ne_zero with h|h
  · refine ⟨true,?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds h] with x hx
    exact iff_of_true hx rfl
  exact ⟨false,h.mono (fun _ hx => iff_of_false hx (by decide))⟩

private theorem piece {F D : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn F (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt F (D x) x) (hD : ContinuousOn D (Ioo a b))
    (hh : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, D x=0 → D y=0) : IntegrableOn D (Icc a b) := by
  apply (integrableOn_Icc_iff_integrableOn_Ioo).mpr
  by_cases hp : ∀ x ∈ Ioo a b, 0 ≤ D x
  · exact (intervalIntegral.integrableOn_deriv_of_nonneg hc hd hp).mono_set Ioo_subset_Ioc_self
  push Not at hp
  obtain ⟨x,hx,hp⟩ := hp
  have hs : ∀ y ∈ Ioo a b, 0 ≤ -D y := by
    intro y hy
    by_contra! h
    obtain ⟨z,hz,hzero⟩ := isPreconnected_Ioo.intermediate_value hx hy hD
      (show (0:ℝ) ∈ Icc (D x) (D y) by exact ⟨hp.le,by linarith⟩)
    exact hp.ne (hh z hz x hx hzero)
  have ht : IntegrableOn (fun y => -D y) (Ioo a b) :=
    (intervalIntegral.integrableOn_deriv_of_nonneg hc.neg (fun y h => (hd y h).neg) hs).mono_set
      Ioo_subset_Ioc_self
  exact ht.neg.congr (.of_forall (fun y => neg_neg _))

private theorem extend {F : ℝ → ℝ} (hc : ∀ y ∈ Ioo l u, ContinuousAt F y)
    (h₀ : ContinuousWithinAt F (Ioo l u) l) (h₁ : ContinuousWithinAt F (Ioo l u) u)
    (hu : l < u) : ContinuousOn F (Icc l u) := by
  intro y hy
  rcases hy.1.eq_or_lt with he|hL
  · subst y
    apply h₀.insert.mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds hu)] with x hx hx'
    exact hx.1.eq_or_lt.elim (fun h => Or.inl h.symm) (fun h => Or.inr ⟨h,hx'⟩)
  rcases hy.2.eq_or_lt with he|hU
  · subst y
    apply h₁.insert.mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (eventually_gt_nhds hu)] with x hx hx'
    exact hx.2.eq_or_lt.elim (fun h => Or.inl h) (fun h => Or.inr ⟨hx',h⟩)
  exact (hc y ⟨hL,hU⟩).continuousWithinAt


private theorem convergence {F D : ℝ → ℝ} (hp : 0 < l) (hu : l < u)
    (hc : ContinuousOn F (Icc l u)) (hd : ∀ y ∈ Ioo l u, HasDerivAt F (D y) y)
    (hh : ∀ y ∈ Ioo l u, ContinuousAt D y)
    (hn : ∀ y ∈ Ioo l u, D y=0 ↔ p.R y=0) :
    IntegrableOn D (Icc l u) := by
  have hI {a b : ℝ} (ha : l ≤ a) (hb : b ≤ u) {z : Bool}
      (hg : ∀ y ∈ Ioo a b, p.R y=0 ↔ z=true) : IntegrableOn D (Icc a b) := by
    have hs := Ioo_subset_Ioo ha hb
    apply piece (hc.mono (Icc_subset_Icc ha hb)) (fun x h => hd x (hs h))
      (fun x h => (hh x (hs h)).continuousWithinAt)
    intro x hx y hy H
    exact ((hn y (hs hy)).trans (hg y hy)).mpr (((hn x (hs hx)).trans (hg x hx)).mp H)
  obtain ⟨L,hL⟩ := either (p := p) hp
  obtain ⟨U,hU⟩ := either (p := p) (hp.trans hu)
  have h₀ : ∀ᶠ y in 𝓝[>] l, p.R y=0 ↔ L=true :=
    hL.filter_mono (nhdsWithin_mono l (fun _ h => (show l < _ from h).ne'))
  have h₁ : ∀ᶠ y in 𝓝[<] u, p.R y=0 ↔ U=true :=
    hU.filter_mono (nhdsWithin_mono u (fun _ h => (show _ < u from h).ne))
  obtain ⟨b,hb,hb₁⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h₀
  obtain ⟨a,ha,ha₁⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h₁
  obtain ⟨d,hd₁,hd₂⟩ := exists_between (lt_min hb hu)
  have hdu := hd₂.trans_le (min_le_right _ _)
  obtain ⟨e,he₁,he₂⟩ := exists_between (max_lt ha hdu)
  have hde := (le_max_right _ _).trans_lt he₁
  have hl' := hI le_rfl hdu.le (z := L) (fun _ h =>
    hb₁ ⟨h.1,(h.2.trans hd₂).trans_le (min_le_left _ _)⟩)
  have hu' := hI (hd₁.trans hde).le le_rfl (z := U) (fun _ h =>
    ha₁ ⟨(le_max_left _ _).trans_lt (he₁.trans h.1),h.2⟩)
  have hx : ContinuousOn D (Icc d e) :=
    fun x h => (hh x ⟨hd₁.trans_le h.1,h.2.trans_lt he₂⟩).continuousWithinAt
  rw [←Icc_union_Icc_eq_Icc (hd₁.trans hde).le he₂.le,←Icc_union_Icc_eq_Icc hd₁.le hde.le]
  exact (hl'.union hx.integrableOn_Icc).union hu'


def vanishes (f : Branch) (l u e : ℝ) :=
  Tendsto (fun y => f.X y*f.H y) (𝓝[Ioo l u] e) (𝓝 0)

private theorem ends {e : ℝ} (h : End p f g l u e) :
    vanishes f l u e ∧ vanishes g l u e := by
  rcases h with ⟨c,hf,hg⟩|⟨hf,hg⟩
  · unfold vanishes
    exact ⟨by simpa only [zero_mul] using hf.speed.mul hf.common,
      by simpa only [zero_mul] using hg.speed.mul hg.common⟩
  exact ⟨hf.velocity,hg.velocity⟩

private theorem vel (hf : f.Curve p l u) (hu : l < u)
    (h₀ : vanishes f l u l) (h₁ : vanishes f l u u) :
    ContinuousOn (fun y => f.X y*f.H y) (Icc l u) := by
  have h (e : ℝ) (he : e ∉ Ioo l u) (ht : vanishes f l u e) :
      ContinuousWithinAt (fun y => f.X y*f.H y) (Ioo l u) e := by
    unfold ContinuousWithinAt
    simpa only [hf.outside _ he,mul_zero,vanishes] using ht
  exact extend (fun y hy => (hf.motion _ hy).curve.continuousAt.mul (hf.motion _ hy).adjoint.continuousAt)
    (h l (by simp) h₀) (h u (by simp) h₁) hu

theorem factor_integral (hf : f.Curve p l u) (hl : 0 < l) (hu : l < u)
    (h₀ : vanishes f l u l) (h₁ : vanishes f l u u)
    (hn : ∀ y ∈ Ioo l u, f.H y ≠ 0) : IntegrableOn (f.factorD p 1) (Icc l u) := by
  have hc : ContinuousOn (f.factor p 1) (Icc l u) := by
    have h : ContinuousOn (fun y : ℝ => y^(-1-p.q)) (Icc l u) := fun _ hy =>
      (Real.continuousAt_rpow_const _ _ (Or.inl (hl.trans_le hy.1).ne')).continuousWithinAt
    exact (continuousOn_const.mul h).mul (vel hf hu h₀ h₁)
  apply convergence (p := p) hl hu hc (fun y h => (hf.motion y h).accumulate (hl.trans h.1))
  · intro y hy
    have h := hl.trans hy.1
    have hR := (analytic (p := p) h).continuousAt
    have hX := (hf.motion _ hy).curve.continuousAt
    have hH := (hf.motion _ hy).adjoint.continuousAt
    have hn := (hf.motion _ hy).moves
    have hw := Real.continuousAt_rpow_const y (-1-p.q) (Or.inl h.ne')
    unfold Branch.factorD
    fun_prop (disch := assumption)
  intro y hy
  have h := hl.trans hy.1
  have hX := (hf.motion _ hy).moves
  have hw : y^(-1-p.q) ≠ 0 := by positivity
  simp [Branch.factorD,hn y hy,hw,h.ne',hX]


private def a₀ (p : Params) (y : ℝ) := r p.q y*
  (p.q*p.A*p.t/y+(1-2*p.q)*p.C*y-diry p*(1-p.A+y-2*p.q*p.A*p.t/y)/y)
private def a₁ (p : Params) (y : ℝ) := r p.q y*(-p.q/y-diry p*p.q/y^2)
private def aF (p : Params) (y : ℝ) := -r p.q y*diry p/(y^(-1-p.q)*y)

private theorem decomposes (hy : 0 < y) (hn : f.X y ≠ 0) :
    action p f y=a₀ p y*f.H y+a₁ p y*(f.X y*f.H y)+aF p y*f.factorD p 1 y := by
  have hh : y^(-1-p.q) ≠ 0 := by positivity
  unfold action a₀ a₁ aF dirx fieldx xpos Branch.factorD
  rw [p.R_expand hy.ne']
  simp only [p.field_eval]
  field_simp;ring

private theorem coefficients (hy : 0 < y) :
    ContinuousAt (a₀ p) y ∧ ContinuousAt (a₁ p) y ∧ ContinuousAt (aF p) y := by
  have hr := (dr (q := p.q) hy).continuousAt
  have hw := Real.continuousAt_rpow_const y (-1-p.q) (Or.inl hy.ne')
  unfold a₀ a₁ aF
  refine ⟨?_,?_,?_⟩ <;> fun_prop (disch := positivity)

theorem absolute (hf : f.Curve p l u) (hl : 0 < l) (hu : l < u)
    (h₀ : vanishes f l u l) (h₁ : vanishes f l u u)
    (hn : ∀ y ∈ Ioo l u, f.H y ≠ 0) (hi : IntegrableOn f.H (Ioo l u)) :
    IntegrableOn (action p f) (Ioi 0) := by
  have hc (k : ℝ → ℝ) (hh : ∀ y, 0 < y → ContinuousAt k y) {j : ℝ → ℝ}
      (hi : IntegrableOn j (Ioo l u)) : IntegrableOn (fun y => k y*j y) (Ioo l u) :=
    hi.continuousOn_mul_of_subset (fun _ hx => (hh _ (hl.trans_le hx.1)).continuousWithinAt)
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  have hF := factor_integral hf hl hu h₀ h₁ hn
  have hH := hc (a₀ p) (fun _ h => (coefficients h).1) hi
  have hX := hc (a₁ p) (fun _ h => (coefficients h).2.1)
    ((vel hf hu h₀ h₁).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  have hR := hc (aF p) (fun _ h => (coefficients h).2.2) (hF.mono_set Ioo_subset_Icc_self)
  have ht : IntegrableOn (action p f) (Ioo l u) :=
    IntegrableOn.congr_fun ((hH.add hX).add hR)
      (fun y hy => (decomposes (hl.trans hy.1) (hf.motion _ hy).moves).symm) measurableSet_Ioo
  exact (ht.integrable_of_forall_notMem_eq_zero (by
    intro y hy; simp [action,hf.outside _ hy])).integrableOn


private theorem flux_limit (hp : Basic p) (hA : 1 < p.A)
    {e d : ℝ} (he : 0 < e) (hn : e ≠ p.A)
    (hv : vanishes f l u e) (hs : Tendsto f.X (𝓝[Ioo l u] e) (𝓝 0))
    (hR : Tendsto (fun y => p.R y*f.H y) (𝓝[Ioo l u] e) (𝓝 d)) :
    Tendsto (correction p f) (𝓝[Ioo l u] e) (𝓝 (r p.q e*(lower p e*d))) := by
  have hi : Tendsto (fun x : ℝ => x) (𝓝[Ioo l u] e) (𝓝 e) := continuousWithinAt_id
  have hr := (dr (q := p.q) he).continuousAt.tendsto.comp hi
  have hd := (dder hp he).continuousAt
  have hh : p.h e ≠ 0 := div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hn) (by positivity)) he.ne'
  have hH : ContinuousAt p.h e := by unfold Params.h;fun_prop (disch := positivity)
  have hl : ContinuousAt (lower p) e := by unfold lower;fun_prop (disch := assumption)
  have hc : ContinuousAt (fun y => 1+p.q*p.t/y-t p*ChamberCollision.d p.q p.A y) e := by
    fun_prop (disch := positivity)
  have hT := (hc.tendsto.comp hi).add ((hs.const_mul (t p)).div hi he.ne')
  have h := hr.mul ((hv.mul hT).add ((hl.tendsto.comp hi).mul hR))
  simp only [zero_mul,zero_add] at h
  apply h.congr'
  filter_upwards [hi.eventually (eventually_gt_nhds he),hi.eventually (eventually_ne_nhds hn)]
    with y hy hd
  exact (vertex hp hA hy hd).symm

def deltaF (p : Params) (f g : Branch) (y : ℝ) := correction p f y - correction p g y
def deltaY (p : Params) (f g : Branch) (y : ℝ) := action p f y-action p g y

theorem endpoint (hp : Basic p) (hA : 1 < p.A) {e : ℝ}
    (he : 0 < e) (hn : e ≠ p.A) (h : End p f g l u e) :
    Tendsto (deltaF p f g) (𝓝[Ioo l u] e) (𝓝 0) := by
  have hd := ends h
  have hg := (analytic (p := p) he).continuousAt.continuousWithinAt (s := Ioo l u)
  unfold deltaF
  rcases h with ⟨a,h₁,h₂⟩|⟨h₁,h₂⟩
  · have H := flux_limit hp hA he hn hd.1 h₁.speed (hg.tendsto.mul h₁.common)
    have H' := flux_limit hp hA he hn hd.2 h₂.speed (hg.tendsto.mul h₂.common)
    simpa only [sub_self] using H.sub H'
  have H := flux_limit hp hA he hn hd.1 h₁.speed h₁.force
  have H' := flux_limit hp hA he hn hd.2 h₂.speed h₂.force
  simpa only [sub_self] using H.sub H'

private theorem outside (hf : f.Curve p l u) (hg : g.Curve p l u) (hy : y ∉ Ioo l u) :
    deltaY p f g y=0 ∧ deltaF p f g y=0 ∧ E f g y=0 := by
  simp [deltaY,deltaF,action,correction,Branch.Z,E,hf.outside _ hy,hg.outside _ hy]


def surface (p : Params) (V : ℝ → ℝ) (y : ℝ) := equivalent p y*r p.q y*V y

private theorem pressure (hp : Basic p) (hA : 1 < p.A)
    {V : ℝ → ℝ} {M m d S : ℝ} (W : Row p.q p.A V M m d S)
    (I : Identity p.q p.A p.α p.β p.θ M m d S) :
    Reads (surface p V) (b p*M+w p*S) := by
  let a := t p*b₁ p.q p.A p.α p.β p.θ
  let e := b p+t p*c₁ p.q p.A p.α p.β p.θ
  let j := t p*p.β*dminus p.q p.A
  have hs : surface p V = fun y => a*first p.q V y+e*mass p.q V y-
      j*ChamberLoopBarrier.moment p.q V y := by
    funext y
    unfold surface equivalent first ChamberLoopBarrier.moment mass a e j
    rw [amount_eq hp];ring
  rw [hs]
  have h₁ := W.ave.1.const_mul a
  have h₂ := W.nrm.1.const_mul e
  have h₃ := W.smooth.1.const_mul j
  have h₄ : IntegrableOn (fun y => a*first p.q V y+e*mass p.q V y) (Ioi 0) := h₁.add h₂
  refine ⟨h₄.sub h₃,?_⟩
  rw [integral_sub h₄ h₃,integral_add h₁ h₂,integral_const_mul,integral_const_mul,
    integral_const_mul,W.ave.2,W.nrm.2,W.smooth.2,← scale_action hp hA,scale_eq hp]
  unfold Identity at I
  dsimp only [a,e,j]
  linear_combination t p*I

theorem transfer {G F J : ℝ → ℝ} {Y : ℝ} (hl : 0 < l) (hlu : l < u)
    (hY : IntegrableOn F (Ioi 0)) (hJ : Reads J Y)
    (hd : ∀ y ∈ Ioo l u, HasDerivAt G (F y-J y) y)
    (he : ∀ y ∉ Ioo l u, G y=0 ∧ F y-J y=0)
    (hor : Tendsto G (𝓝[Ioo l u] l) (𝓝 0)) (hve : Tendsto G (𝓝[Ioo l u] u) (𝓝 0)) :
    Reads F Y := by
  let D (y : ℝ) := F y-J y
  have hD : IntegrableOn D (Ioi 0) := hY.sub hJ.1
  have ho (e : ℝ) (h : e ∉ Ioo l u) : G e=0 ∧ D e=0 := he _ h
  have hxl := (ho l (by simp)).1
  have hxu := (ho u (by simp)).1
  have hc : ContinuousOn G (Icc l u) := by
    apply extend (fun y h => (hd y h).continuousAt) ?_ ?_ hlu
    · unfold ContinuousWithinAt; rw [hxl];exact hor
    unfold ContinuousWithinAt; rw [hxu];exact hve
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hlu.le).mpr
    (hD.mono_set (fun x hx => hl.trans hx.1))
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlu.le hc (f' := D) hd hi
  rw [intervalIntegral.integral_of_le hlu.le,hxl,hxu,sub_self] at ht
  have h₁' : (∫ y in Ioc 0 l, D y)=0 := setIntegral_eq_zero_of_forall_eq_zero
    (fun x hx => (ho x (fun h => hx.2.not_gt h.1)).2)
  have h₂' : (∫ y in Ioi u, D y)=0 := setIntegral_eq_zero_of_forall_eq_zero
    (fun x hx => (ho x (fun h => (show u < x from hx).asymm h.2)).2)
  have hz : (∫ y in Ioi 0, D y)=0 := by
    rw [split hl.le hD,split hlu.le (hD.mono_set (Ioi_subset_Ioi hl.le)),h₁',ht,h₂'];ring
  unfold D at hz
  rw [integral_sub hY hJ.1,hJ.2,sub_eq_zero] at hz
  exact ⟨hY,hz⟩

theorem paired (hp : Basic p) (hA : 1 < p.A)
    (hl : 0 < l) (hlA : l < p.A) (hu : p.A < u)
    (hf : f.Curve p l u) (hg : g.Curve p l u)
    (h₀ : End p f g l u l) (h₁ : End p f g l u u)
    (hnf : ∀ y ∈ Ioo l u, f.H y ≠ 0) (hng : ∀ y ∈ Ioo l u, g.H y ≠ 0)
    (hif : IntegrableOn f.H (Ioo l u)) (hig : IntegrableOn g.H (Ioo l u))
    {M m d S : ℝ} (W : Row p.q p.A (E f g) M m d S)
    (I : Identity p.q p.A p.α p.β p.θ M m d S) :
    Reads (deltaY p f g) (b p*M+w p*S) := by
  have hlu := hlA.trans hu
  have hJ := pressure hp hA W I
  have hY : IntegrableOn (deltaY p f g) (Ioi 0) :=
    (absolute hf hl hlu (ends h₀).1 (ends h₁).1 hnf hif).sub
      (absolute hg hl hlu (ends h₀).2 (ends h₁).2 hng hig)
  let G := deltaF p f g
  let D (y : ℝ) := deltaY p f g y-surface p (E f g) y
  have hd (y : ℝ) (hy : y ∈ Ioo l u) : HasDerivAt G (D y) y := by
    refine ((regular_variation hp hA (hl.trans hy.1) (hf.motion y hy)).fun_sub
      (regular_variation hp hA (hl.trans hy.1) (hg.motion y hy))).congr_deriv ?_
    unfold D deltaY surface E;ring
  have ho (e : ℝ) (he : e ∉ Ioo l u) : G e=0 ∧ D e=0 := by
    have h := outside hf hg he
    exact ⟨h.2.1,by simp only [D,surface,h.1,h.2.2,mul_zero,sub_self]⟩

  exact transfer hl hlu hY hJ hd ho (endpoint hp hA hl hlA.ne h₀)
    (endpoint hp hA (hp.apos.trans hu) hu.ne' h₁)


def yA (p : Params) := 2/(1+p.A)-p.k
def ye (p : Params) := (1-2*p.q)*p.C-p.e/(1+p.A)
def yj (p : Params) := -2*p.j/(1+p.A)
def stationary (p : Params) (y : ℝ) :=
  -p.t+(2*p.A-1)*p.t/y+2*p.q*p.A*p.t^2/y^2

private theorem derivR (hy : y ≠ 0) :
    deriv p.R y=2*p.C*y+p.e-(p.A-1)*p.A*p.t/y^2-2*p.q*p.A^2*p.t^2/y^3 := by
  let i := hasDerivAt_id' y
  let a := (((i.fun_pow 2).const_mul p.C).fun_add (i.const_mul p.e)).add_const p.j
  let h₁ := (hasDerivAt_const y ((p.A-1)*p.A*p.t)).fun_div i hy
  let h₂ := (hasDerivAt_const y (p.q*p.A^2*p.t^2)).fun_div (i.fun_pow 2) (pow_ne_zero _ hy)
  let hh := ((a.sub_const (p.A*p.t)).fun_add h₁).fun_add h₂
  have he : p.R =ᶠ[𝓝 y] fun x => p.C*x^2+p.e*x+p.j-p.A*p.t+
      (p.A-1)*p.A*p.t/x+p.q*p.A^2*p.t^2/x^2 := by
    filter_upwards [eventually_ne_nhds hy] with x hx
    exact p.R_expand hx
  rw [(hh.congr_of_eventuallyEq he).deriv]
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp;ring

theorem opposite (hp : Basic p) (hv : 0 < v)
    (h₀ : p.R (-v)=0) (h₁ : deriv p.R (-v)=0) :
    yA p*stationary p (-v)-v*ye p+yj p=b p+w p*Kv p.q p.A v := by
  have ha := hp.apos
  have hq := hp.qpos
  have hn := (neg_ne_zero.mpr hv.ne')
  rw [p.R_expand hn] at h₀
  rw [derivR hn] at h₁
  have he : p.e=(p.A-1)*p.A*p.t/(-v)^2+2*p.q*p.A^2*p.t^2/(-v)^3-2*p.C*(-v) := by
    linarith only [h₁]
  have hj : p.j=p.A*p.t-p.C*(-v)^2-p.e*(-v)-(p.A-1)*p.A*p.t/(-v)-p.q*p.A^2*p.t^2/(-v)^2 := by
    linarith only [h₀]
  unfold yA ye yj stationary b w ell diry Kv Params.α Params.k
  rw [p.R_expand ha.ne',hj,he]
  unfold Params.t
  field_simp;ring

theorem ascending (hA : 2 < p.A) (hq : p.q < 1/3) : yA p < 0 := by
  unfold yA Params.k
  rw [sub_neg,div_lt_iff₀ (by linarith)]
  nlinarith only [hA,hq,mul_pos (sub_pos.mpr hA) (sub_pos.mpr hq)]


/-- The A-direction with q,C,e,j fixed, and the exact correction for
    the dilation that restores the damping root -1. -/
def actionA (p : Params) (f : Branch) (y : ℝ) :=
  let x := xpos p (f.X y) y
  r p.q y*f.H y*(-x-p.t*fieldx p x y/f.X y)
def dilation (p : Params) (f : Branch) (y : ℝ) :=
  let x := xpos p (f.X y) y
  r p.q y*f.H y*(fieldx p x y*y-f.X y*x)/(1+p.A)
def deltaA (p : Params) (f g : Branch) (y : ℝ) := actionA p f y-actionA p g y
def change (p : Params) (f g : Branch) (y : ℝ) := dilation p f y-dilation p g y

private theorem dx (hp : Basic p) (hy : 0 < y) (hm : f.Motion p y) :
    let x := xpos p (f.X y) y
    HasDerivAt (fun y => fieldx p (xpos p (f.X y) y) y)
      ((2*p.q*x+1-p.A+y)*fieldx p x y/f.X y+x+2*p.C*y+p.e) y := by
  let G := hasDerivAt_id' y
  let H := xpos_motion hp hy hm
  let u := ((H.fun_pow 2).const_mul p.q).fun_add ((G.const_add (1-p.A)).fun_mul H)
  let v := ((u.fun_add ((G.fun_pow 2).const_mul p.C)).fun_add (G.const_mul p.e)).add_const p.j
  have he : (fun y => fieldx p (xpos p (f.X y) y) y) = fun y =>
      p.q*(xpos p (f.X y) y)^2+(1-p.A+y)*xpos p (f.X y) y+p.C*y^2+p.e*y+p.j := by
    funext y;rw [fieldx,p.field_eval]
  rw [he]
  refine v.congr_deriv ?_
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one];ring

theorem dilation_variation (hp : Basic p) (hy : 0 < y) (hm : f.Motion p y) :
    HasDerivAt (dilation p f)
      (yA p*actionA p f y+(ye p*y+yj p)*r p.q y*f.H y-action p f y) y := by
  have hr := (dr (q := p.q) hy).fun_mul hm.adjoint
  have h₁ := (dx hp hy hm).fun_mul (hasDerivAt_id' y)
  have h₂ := hm.curve.fun_mul (xpos_motion hp hy hm)
  refine ((hr.fun_mul (h₁.fun_sub h₂)).div_const (1+p.A)).congr_deriv ?_
  have hn := hm.moves
  have hq := hp.qpos
  have ha := hp.apos
  unfold Branch.speedD Branch.weightD action actionA dirx diry yA ye yj fieldx xpos
  rw [p.R_expand hy.ne']
  simp only [p.field_eval]
  unfold Params.h Params.k Params.t
  field_simp;ring

theorem dilation_value (hy : 0 < y) :
    dilation p f y=r p.q y/(1+p.A)*
      ((f.X y*f.H y)*(1-p.A+y+(1-2*p.q)*p.A*p.t/y+(p.q-1)*f.X y/y)
        +y*(p.R y*f.H y)) := by
  unfold dilation fieldx xpos
  rw [p.R_expand hy.ne']
  simp only [p.field_eval]
  field_simp;ring


private theorem dilation_limit {e d : ℝ} (he : 0 < e)
    (hv : vanishes f l u e) (hs : Tendsto f.X (𝓝[Ioo l u] e) (𝓝 0))
    (hR : Tendsto (fun y => p.R y*f.H y) (𝓝[Ioo l u] e) (𝓝 d)) :
    Tendsto (dilation p f) (𝓝[Ioo l u] e) (𝓝 (r p.q e/(1+p.A)*(e*d))) := by
  have hi : Tendsto (fun x : ℝ => x) (𝓝[Ioo l u] e) (𝓝 e) := continuousWithinAt_id
  have hr := ((dr (q := p.q) he).continuousAt.tendsto.comp hi).div_const (1+p.A)
  have hc : ContinuousAt (fun y : ℝ => 1-p.A+y+(1-2*p.q)*p.A*p.t/y) e := by
    fun_prop (disch := positivity)
  have hT := (hc.tendsto.comp hi).add ((hs.const_mul (p.q-1)).div hi he.ne')
  have h := hr.mul ((hv.mul hT).add (hi.mul hR))
  simp only [zero_mul,zero_add] at h
  apply h.congr'
  filter_upwards [hi.eventually (eventually_gt_nhds he)] with y hy
  exact (dilation_value hy).symm

private theorem sealed {e : ℝ} (he : 0 < e) (h : End p f g l u e) :
    Tendsto (change p f g) (𝓝[Ioo l u] e) (𝓝 0) := by
  have hd := ends h
  have hg := (analytic (p := p) he).continuousAt.continuousWithinAt (s := Ioo l u)
  unfold change
  rcases h with ⟨a,h₁,h₂⟩|⟨h₁,h₂⟩
  · have H := dilation_limit he hd.1 h₁.speed (hg.tendsto.mul h₁.common)
    have H' := dilation_limit he hd.2 h₂.speed (hg.tendsto.mul h₂.common)
    simpa only [sub_self] using H.sub H'
  have H := dilation_limit he hd.1 h₁.speed h₁.force
  have H' := dilation_limit he hd.2 h₂.speed h₂.force
  simpa only [sub_self] using H.sub H'

theorem absoluteQ (hp : -1 < p.q) (hf : f.Curve p l u) (hl : 0 < l) (hu : l < u)
    (h₀ : vanishes f l u l) (h₁ : vanishes f l u u)
    (hn : ∀ y ∈ Ioo l u, f.H y ≠ 0) (hi : IntegrableOn f.H (Ioo l u)) :
    IntegrableOn (actionA p f) (Ioi 0) := by
  let M (y : ℝ) := (p.A*p.t/y-(1-2*p.q)*p.C*y)*r p.q y
  let N (y : ℝ) := r p.q y/y
  have hc : ContinuousOn M (Icc l u) := by
    intro x hx
    have ht := hl.trans_le hx.1
    have hr := (dr (q := p.q) ht).continuousAt
    apply ContinuousAt.continuousWithinAt
    unfold M
    fun_prop (disch := positivity)
  have hd : ContinuousOn N (Icc l u) := by
    intro x hx
    have ht := hl.trans_le hx.1
    exact ((dr ht).continuousAt.div continuousAt_id ht.ne').continuousWithinAt
  have hm := hi.continuousOn_mul_of_subset hc isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  have hs : IntegrableOn (fun x => N x*(f.X x*f.H x)) (Ioo l u) :=
    ((hd.mul (vel hf hu h₀ h₁)).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hY : IntegrableOn (action p f) (Ioo l u) :=
    (absolute hf hl hu h₀ h₁ hn hi).mono_set (fun _ h => hl.trans h.1)
  have he : IntegrableOn (actionA p f) (Ioo l u) := by
    refine IntegrableOn.congr_fun (((hY.add hm).sub hs).div_const (1+p.q)) ?_ measurableSet_Ioo
    intro x hx
    have hq : 0 < 1+p.q := by linarith only [hp]
    have hk := hl.trans hx.1
    have hm := (hf.motion _ hx).moves
    simp only [Pi.sub_apply,Pi.add_apply]
    unfold action actionA dirx diry M N xpos
    field_simp;ring
  exact (he.integrable_of_forall_notMem_eq_zero (by
    intro y hy; simp [actionA,hf.outside _ hy])).integrableOn


theorem absoluteA (hp : Basic p) (hf : f.Curve p l u) (hl : 0 < l) (hu : l < u)
    (h₀ : vanishes f l u l) (h₁ : vanishes f l u u)
    (hn : ∀ y ∈ Ioo l u, f.H y ≠ 0) (hi : IntegrableOn f.H (Ioo l u)) :
    IntegrableOn (actionA p f) (Ioi 0) :=
  absoluteQ (by linarith only [hp.qpos]) hf hl hu h₀ h₁ hn hi

def chart (p : Params) (f g : Branch) (y : ℝ) :=
  yA p*deltaA p f g y+ye p*first p.q (E f g) y+yj p*mass p.q (E f g) y

/-- The A,e,j rows are the physical planar integrals. Their
    linear combination under the restored Y deformation is exactly
    the regularized response, in arbitrary mass units. -/
theorem normalized (hp : Basic p) (hA : 1 < p.A)
    (hl : 0 < l) (hlA : l < p.A) (hu : p.A < u)
    (hf : f.Curve p l u) (hg : g.Curve p l u)
    (h₀ : End p f g l u l) (h₁ : End p f g l u u)
    (hnf : ∀ y ∈ Ioo l u, f.H y ≠ 0) (hng : ∀ y ∈ Ioo l u, g.H y ≠ 0)
    (hif : IntegrableOn f.H (Ioo l u)) (hig : IntegrableOn g.H (Ioo l u))
    {M m d S : ℝ} (W : Row p.q p.A (E f g) M m d S)
    (I : Identity p.q p.A p.α p.β p.θ M m d S) :
    IntegrableOn (deltaA p f g) (Ioi 0) ∧
    yA p*(∫ y in Ioi 0, deltaA p f g y)+ye p*m+yj p*M=b p*M+w p*S := by
  have hlu := hlA.trans hu
  have hJ := paired hp hA hl hlA hu hf hg h₀ h₁ hnf hng hif hig W I
  have hY : IntegrableOn (deltaA p f g) (Ioi 0) :=
    (absoluteA hp hf hl hlu (ends h₀).1 (ends h₁).1 hnf hif).sub
      (absoluteA hp hg hl hlu (ends h₀).2 (ends h₁).2 hng hig)
  have h₁' := hY.const_mul (yA p)
  have h₂ := W.ave.1.const_mul (ye p)
  have h₃ := W.nrm.1.const_mul (yj p)
  have h₄ : IntegrableOn (fun y => yA p*deltaA p f g y+ye p*first p.q (E f g) y) (Ioi 0) :=
    h₁'.add h₂
  have hX : IntegrableOn (chart p f g) (Ioi 0) := h₄.add h₃
  have hd (y : ℝ) (hy : y ∈ Ioo l u) :
      HasDerivAt (change p f g) (chart p f g y-deltaY p f g y) y := by
    refine ((dilation_variation hp (hl.trans hy.1) (hf.motion y hy)).fun_sub
      (dilation_variation hp (hl.trans hy.1) (hg.motion y hy))).congr_deriv ?_
    unfold chart deltaA first mass deltaY E;ring
  have ho (y : ℝ) (hy : y ∉ Ioo l u) : change p f g y=0 ∧ chart p f g y-deltaY p f g y=0 := by
    simp [change,dilation,chart,deltaA,actionA,first,mass,deltaY,action,E,hf.outside _ hy,hg.outside _ hy]
  have ht := (transfer hl hlu hX hJ hd ho (sealed hl h₀) (sealed (hl.trans hlu) h₁)).2
  unfold chart at ht
  rw [integral_add h₄ h₃,integral_add h₁' h₂,integral_const_mul,integral_const_mul,
    integral_const_mul,W.ave.2,W.nrm.2] at ht
  exact ⟨hY,ht⟩

def line (p : Params) (a e j s : ℝ) : Params :=
  ⟨p.q,p.C,p.A+s*a,p.e+s*e,p.j+s*j⟩

/-- A stationary value may be read along any differentiable path
    of ordinates through the double root. -/
theorem moving_root (a e j : ℝ) {path : ℝ → ℝ}
    (hd : DifferentiableAt ℝ path 0) (hv : 0 < v)
    (he : path 0= -v) (hr : deriv p.R (-v)=0) :
    HasDerivAt (fun s => (line p a e j s).R (path s))
      (a*stationary p (-v)-e*v+j) 0 := by
  let F (y : ℝ) := a*stationary p y+e*y+j
  let T (y : ℝ) := a^2*(p.t/y+p.q*p.t^2/y^2)
  have hn : path 0 ≠ 0 := by rw [he]; exact neg_ne_zero.mpr hv.ne'
  have h : (fun s => (line p a e j s).R (path s)) =ᶠ[𝓝 0]
      (fun s => p.R (path s)+s*F (path s)+s^2*T (path s)) := by
    filter_upwards [hd.continuousAt.eventually_ne hn] with s hs
    rw [Params.R_expand _ hs,Params.R_expand _ hs]
    unfold F T stationary line Params.t
    ring
  have hF : DifferentiableAt ℝ F (path 0) := by
    unfold F stationary
    fun_prop (disch := positivity)
  have hT : DifferentiableAt ℝ T (path 0) := by
    unfold T
    fun_prop (disch := positivity)
  have hR : DifferentiableAt ℝ p.R (path 0) := by
    let G (s : ℝ) := p.C*s^2+p.e*s+p.j-p.A*p.t +
      (p.A-1)*p.A*p.t/s+p.q*p.A^2*p.t^2/s^2
    have hg : DifferentiableAt ℝ G (path 0) := by
      unfold G
      fun_prop (disch := positivity)
    apply hg.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hn] with x hx
    exact p.R_expand hx
  let i := hasDerivAt_id' (0:ℝ)
  let d := hd.hasDerivAt
  let H := hR.hasDerivAt.comp 0 d
  let U := i.fun_mul (hF.hasDerivAt.comp 0 d)
  let V := (i.fun_pow 2).fun_mul (hT.hasDerivAt.comp 0 d)
  refine (((H.fun_add U).fun_add V).congr_of_eventuallyEq h).congr_deriv ?_
  simp only [Function.comp_apply,he,hr,F,Nat.cast_ofNat,Nat.reduceSub]
  ring

theorem field_line (p : Params) (a e j s : ℝ) (z : Plane) :
    (line p a e j s).field.eval z =
      p.field.eval z + s • ((-a*z.1+e*z.2+j,a*p.t) : Plane) := by
  simp only [Params.field_eval,line,Params.t]
  ext <;> dsimp <;> ring
end ChamberResponse
