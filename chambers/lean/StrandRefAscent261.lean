/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Local copy of ChamberAscent.lean from the manuscript archive.
   Only imports have been renamed. -/

import StrandRefLoopBarrier261

/- Signed variation of an enclosing loop and a regular contact
   at an opposite equilibrium collision. Signs of densities and
   analytic identities are assumptions, specified independently
   for both normalizations. -/

noncomputable section
open Set Filter MeasureTheory ChamberLoopBarrier
namespace ChamberAscent


def weight (q : ℝ) (w P : ℝ → ℝ) (y : ℝ) := r q y*w y*P y
def moment (q : ℝ) (w P f : ℝ → ℝ) (y : ℝ) := weight q w P y*f y

/-- Density, relative weight and strictly decreasing test. -/
structure Balance (q A : ℝ) (w P f : ℝ → ℝ) : Prop where
  q0 : 0 < q
  q1 : q < 1/2
  positive : ∀ y ∈ Ioi 0, 0 < P y
  mono : MonotoneOn P (Ioi 0)
  anti : StrictAntiOn f (Ioi 0)
  mass : IntegrableOn (weight q w P) (Ioi 0)
  zero : (∫ y in Ioi 0, weight q w P y) = 0
  smooth : IntegrableOn (moment q w P f) (Ioi 0)
  reg : IntegrableOn (pole q A w) (Ioi 0)

/-- The two possible sign patterns, with a terminal switch beyond
    the two interior switches when these occur. -/
structure Pattern (A n : ℝ) (w : ℝ → ℝ) : Prop where
  hi : ∀ y ∈ Ioi n, w y ≤ 0
  low : ((∀ y ∈ Ioc 0 n, 0 ≤ w y) ∧
      (∃ a b, 0 ≤ a ∧ a < b ∧ b ≤ n ∧ ∀ y ∈ Ioo a b, 0 < w y)) ∨
    (∃ l L, Switches A l L w ∧ L < n ∧ ∀ y ∈ Ioc L n, 0 ≤ w y)

variable {q A n a b l L y : ℝ} {P f w : ℝ → ℝ}

theorem pos_integral {d : ℝ → ℝ} (hi : IntegrableOn d (Ioi 0))
    (hn : ∀ y ∈ Ioi 0, 0 ≤ d y) (ha : 0 ≤ a) (hab : a < b)
    (hp : ∀ y ∈ Ioo a b, 0 < d y) : 0 < ∫ y in Ioi 0, d y := by
  have hmn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioi 0)] d := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hn x hx
  apply (integral_pos_iff_support_of_nonneg_ae hmn hi).mpr
  have hh : Ioo a b ⊆ Function.support d := fun y hy => (hp y hy).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hh)
  rw [Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.mpr (show Ioo a b ⊆ Ioi 0 from fun _ h => ha.trans_lt h.1),
    Real.volume_Ioo,ENNReal.ofReal_pos]
  exact sub_pos.mpr hab

private theorem ordered {t : ℝ} (hy : 0 < y) (ht : 0 < t)
    (hq : 0 < P y) (hf : AntitoneOn f (Ioi 0))
    (hi : y ≤ t → 0 ≤ w y) (ho : t < y → w y ≤ 0) :
    f t*weight q w P y ≤ moment q w P f y := by
  have hr := rpos (q := q) hy
  unfold moment weight
  rw [mul_comm (f t)]
  rcases le_or_gt y t with h | h
  · exact mul_le_mul_of_nonneg_left (hf hy ht h)
      (mul_nonneg (mul_nonneg hr.le (hi h)) hq.le)
  exact mul_le_mul_of_nonpos_left (hf ht hy h.le)
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hr.le (ho h)) hq.le)

theorem single (hm : IntegrableOn (weight q w P) (Ioi 0))
    (hj : IntegrableOn (moment q w P f) (Ioi 0)) (hf : StrictAntiOn f (Ioi 0))
    (hp : ∀ y ∈ Ioi 0, 0 < P y)
    (hi : ∀ y ∈ Ioc 0 n, 0 ≤ w y) (ho : ∀ y ∈ Ioi n, w y ≤ 0)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ n) (hpos : ∀ y ∈ Ioo a b, 0 < w y) :
    f n*(∫ y in Ioi 0, weight q w P y) < ∫ y in Ioi 0, moment q w P f y := by
  have hn := (ha.trans_lt hab).trans_le hb
  let d (y : ℝ) := moment q w P f y - f n*weight q w P y
  have hd : IntegrableOn d (Ioi 0) := hj.sub (hm.const_mul _)
  have hd0 (y : ℝ) (hy : 0 < y) : 0 ≤ d y := by
    apply sub_nonneg.mpr
    exact ordered hy hn (hp y hy) hf.antitoneOn (fun h => hi y ⟨hy,h⟩) (ho y)
  have hds (y : ℝ) (hy : y ∈ Ioo a b) : 0 < d y := by
    have hy0 := ha.trans_lt hy.1
    have hh := mul_pos (mul_pos (rpos (q := q) hy0) (hpos y hy)) (hp y hy0)
    have hg := hf hy0 hn (hy.2.trans_le hb)
    unfold d moment weight
    rw [sub_pos,mul_comm (f n)]
    exact mul_lt_mul_of_pos_left hg hh
  have hh := pos_integral hd hd0 ha hab hds
  unfold d at hh
  rwa [integral_sub hj (hm.const_mul _),integral_const_mul,sub_pos] at hh


private theorem Tpos (H : Balance q A w P f) (G : Switches A l L w) (hn : L < n)
    (hp : ∀ y ∈ Ioc L n, 0 ≤ w y) (hm : ∀ y ∈ Ioi n, w y ≤ 0)
    (ht : 0 ≤ ∫ y in Ioi L, weight q w P y) : 0 < ∫ y in Ioi 0, pole q A w y := by
  have ha := G.lpos.trans G.lA
  have hL := ha.trans G.AL
  have hn' := G.AL.trans hn
  have hn0 := ha.trans hn'
  have kk := khigh H.q0 ha hn'
  let c := K q A n/P n
  have hc : 0 < c := div_pos (by linarith only [H.q0,kk]) (H.positive n hn0)
  have hcn : c*P n = K q A n := div_mul_cancel₀ _ (H.positive n hn0).ne'
  have hv (y : ℝ) (hy : L < y) : c*P y*w y ≤ K q A y*w y := by
    have hy0 := hL.trans hy
    rcases le_or_gt y n with h | h
    · apply mul_le_mul_of_nonneg_right _ (hp y ⟨hy,h⟩)
      exact ((mul_le_mul_of_nonneg_left (H.mono hy0 hn0 h) hc.le).trans_eq hcn).trans
        (kdec H.q0 ha (G.AL.trans hy) h)
    apply mul_le_mul_of_nonpos_right _ (hm y h)
    exact ((kdec H.q0 ha hn' h.le).trans_eq hcn.symm).trans
      (mul_le_mul_of_nonneg_left (H.mono hn0 hy0 h.le) hc.le)
  rw [split hL.le H.reg]
  have hi : 0 ≤ ∫ y in Ioc 0 L, pole q A w y := by
    apply setIntegral_nonneg measurableSet_Ioc
    intro y hy
    have hw : w A ≤ w y := by
      rcases le_total y l with h | h
      · exact G.low.le.trans (G.start y ⟨hy.1,h⟩)
      exact (G.box y ⟨h,hy.2⟩).1
    exact mul_nonneg (mul_nonneg (rpos hy.1).le (kpos H.q0 H.q1 ha hy.1)) (sub_nonneg.mpr hw)
  refine add_pos_of_nonneg_of_pos hi ?_
  obtain ⟨hk,hk'⟩ := tail H.q0 ha G.AL
  have hj := H.mass.mono_set (Ioi_subset_Ioi hL.le)
  have he := H.reg.mono_set (Ioi_subset_Ioi hL.le)
  have hs : 0 < -w A*B q A L := mul_pos (neg_pos.mpr G.low) (bpos hL G.AL)
  calc
    (0:ℝ) < -w A*B q A L + c*(∫ y in Ioi L, weight q w P y) :=
      add_pos_of_pos_of_nonneg hs (mul_nonneg hc.le ht)
    _ = ∫ y in Ioi L, (-w A)*(r q y*K q A y) + c*weight q w P y := by
      rw [integral_add (hk.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul,hk']
    _ ≤ _ := by
      have hv' : IntegrableOn (fun y => (-w A)*(r q y*K q A y)+c*weight q w P y) (Ioi L) :=
        (hk.const_mul _).add (hj.const_mul _)
      refine setIntegral_mono_on hv' he measurableSet_Ioi ?_
      intro y hy
      have hc' := mul_le_mul_of_nonneg_left (hv y hy) (rpos (q := q) (hL.trans hy)).le
      unfold pole weight
      linarith only [hc']


private theorem Tneg (H : Balance q A w P f) (G : Switches A l L w) (hn : L < n)
    (hp : ∀ y ∈ Ioc L n, 0 ≤ w y) (hm : ∀ y ∈ Ioi n, w y ≤ 0)
    (ht : (∫ y in Ioi L, weight q w P y) < 0) :
    0 < ∫ y in Ioi 0, moment q w P f y := by
  have hlL := G.lA.trans G.AL
  have hL := G.lpos.trans hlL
  have hn0 := hL.trans hn
  have hsub : Ioc 0 L ⊆ Ioi 0 := fun _ h => h.1
  have hj := H.smooth.mono_set hsub
  have hi := H.mass.mono_set hsub
  have hleft : f l*(∫ y in Ioc 0 L, weight q w P y) ≤ ∫ y in Ioc 0 L, moment q w P f y := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hi.const_mul _) hj measurableSet_Ioc ?_
    intro y hy
    exact ordered hy.1 G.lpos (H.positive y hy.1) H.anti.antitoneOn
      (fun h => G.start y ⟨hy.1,h⟩) (fun h => (G.box y ⟨h.le,hy.2⟩).2)
  have hj' := H.smooth.mono_set (Ioi_subset_Ioi hL.le)
  have hi' := H.mass.mono_set (Ioi_subset_Ioi hL.le)
  have hright : f n*(∫ y in Ioi L, weight q w P y) ≤ ∫ y in Ioi L, moment q w P f y := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hi'.const_mul _) hj' measurableSet_Ioi ?_
    intro y hy
    exact ordered (hL.trans hy) hn0 (H.positive y (hL.trans hy)) H.anti.antitoneOn
      (fun h => hp y ⟨hy,h⟩) (hm y)
  have hh := H.zero
  rw [split hL.le H.mass] at hh
  rw [split hL.le H.smooth]
  have he := H.anti G.lpos hn0 (hlL.trans hn)
  have hv := mul_pos_of_neg_of_neg (sub_neg.mpr he) ht
  nlinarith only [hv,hleft,hright,congrArg (fun x : ℝ => f l*x) hh]

theorem dichotomy (H : Balance q A w P f) (T : Pattern A n w) :
    0 < (∫ y in Ioi 0, pole q A w y) ∨ 0 < (∫ y in Ioi 0, moment q w P f y) := by
  rcases T.low with ⟨hi,a,b,ha,hab,hbn,h⟩ | ⟨l,L,G,hn,hm⟩
  · right
    have hh := single H.mass H.smooth H.anti H.positive hi T.hi ha hab hbn h
    simpa only [H.zero,mul_zero] using hh
  rcases le_or_gt 0 (∫ y in Ioi L, weight q w P y) with hp | hp
  · exact Or.inl (Tpos H G hn hm T.hi hp)
  exact Or.inr (Tneg H G hn hm T.hi hp)


def Reads (g : ℝ → ℝ) (u : ℝ) : Prop :=
  IntegrableOn g (Ioi 0) ∧ (∫ y in Ioi 0, g y)=u

private theorem Reads.linear {g j h : ℝ → ℝ} {u v : ℝ}
    (U : Reads g u) (V : Reads j v) (a b : ℝ)
    (hform : ∀ y ∈ Ioi 0, a*g y+b*j y = h y) :
    Reads h (a*u+b*v) := by
  have he : (fun y => a*g y+b*j y) =ᵐ[(volume : Measure ℝ).restrict (Ioi 0)] h := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact hform y hy
  have h1 := U.1.const_mul a
  have h2 := V.1.const_mul b
  refine ⟨(h1.add h2).congr he,?_⟩
  rw [← integral_congr_ae he,integral_add h1 h2,integral_const_mul,integral_const_mul,U.2,V.2]

/-- Values of the mass, first moment, smooth moment and regularized
    pole in a common normalization. The pole has the sign of minus S₀. -/
structure Row (q A : ℝ) (w : ℝ → ℝ) (M m d S : ℝ) : Prop where
  nrm : Reads (mass q w) M
  ave : Reads (first q w) m
  smooth : Reads (ChamberLoopBarrier.moment q w) d
  reg : Reads (pole q A w) (-S)

def combo (g h : ℝ → ℝ) (a b : ℝ) (y : ℝ) := a*g y-b*h y

variable {M m d S : ℝ}

theorem Row.diff (G : Row q A w M m d S) {v : ℝ → ℝ} {N u e T : ℝ}
    (H : Row q A v N u e T) (a b : ℝ) :
    Row q A (combo w v a b) (a*M-b*N) (a*m-b*u) (a*d-b*e) (a*S-b*T) := by
  constructor
  · rw [show a*M-b*N = a*M+(-b)*N by ring]
    apply G.nrm.linear H.nrm
    intro y _; unfold mass combo; ring
  · rw [show a*m-b*u = a*m+(-b)*u by ring]
    apply G.ave.linear H.ave
    intro y _; unfold first mass combo; ring
  · rw [show a*d-b*e = a*d+(-b)*e by ring]
    apply G.smooth.linear H.smooth
    intro y _; unfold ChamberLoopBarrier.moment mass combo; ring
  rw [show -(a*S-b*T) = a*(-S)+(-b)*(-T) by ring]
  apply G.reg.linear H.reg
  intro y _; unfold pole combo; ring

/-- With nonnegative first-moment difference the regularized
    pole moment already has the strict ordering. -/
theorem unweighted (hq : 0 < q) (hu : q < 1/2) (G : Row q A w 0 m d S)
    (T : Pattern A n w) (hm : 0 ≤ m) : S < 0 := by
  have h : Reads (weight q w (fun _ => 1)) 0 := by
    simpa only [mul_zero,add_zero] using
      (G.nrm.linear G.nrm 1 0 (h := weight q w (fun _ => 1))
        (by intro y _; unfold mass weight; ring))
  have h' : Reads (moment q w (fun _ => 1) (fun y => -y)) (-m) := by
    simpa only [neg_one_mul,zero_mul,add_zero] using
      (G.ave.linear G.ave (-1) 0 (h := moment q w (fun _ => 1) (fun y => -y))
        (by intro y _; unfold moment weight first mass; ring))
  have H : Balance q A w (fun _ => 1) (fun y => -y) :=
    ⟨hq,hu,fun _ _ => one_pos,fun _ _ _ _ _ => le_rfl,
      fun _ _ _ _ h => neg_lt_neg h,h.1,h.2,h'.1,G.reg.1⟩
  rcases dichotomy H T with hk | hj
  · rw [G.reg.2] at hk; linarith
  rw [h'.2] at hj
  linarith


def linear (v y : ℝ) := y+v
def divided (q v y : ℝ) := 1/((1-v)*(1+y)^2)-delta q (-v)/(1+y)
def Kv (q A v : ℝ) := v*((1-2*q)*A-2*q*v)/(A+v)^2
def c₁ (q A α β θ : ℝ) := 2*θ*A/(1+q)+2*α/(1+q)-2*β/(1-q)
def fval (q A : ℝ) := (1-q-q*A)/((1-q)*(1+A)^2)

/-- The root restrictions, coefficient bounds and double-root identity
    used in the pressure calculation are displayed separately. -/
structure Wall (q A α β θ v : ℝ) : Prop where
  q0 : 0 < q
  q1 : q < 1/3
  Asize : 4-2*q ≤ (1+2*q)*A
  a0 : 0 < α
  b0 : 0 < β
  slope : β*fval q A ≤ θ
  small : v < 1
  right : 2*q < (1+2*q)*v
  left : (A-1)*(1+2*q)*v ≤ 2*q*A
  collision : -b₁ q A α β θ*v+c₁ q A α β θ =
    β*dminus q A*delta q (-v) + α*dA q A*Kv q A v

variable {α β θ v : ℝ}

private theorem identity (hv : v < 1) (hy : 0 < y) :
    linear v y*divided q v y = delta q y-delta q (-v) := by
  unfold linear divided delta
  rw [show 1+ -v = 1-v by ring]
  field_simp [(sub_pos.mpr hv).ne']
  ring

namespace Wall
variable (p : Wall q A α β θ v)
include p

theorem A2 : 2 < A := by
  by_contra! h
  nlinarith only [p.Asize,p.q1,mul_nonneg (by linarith [p.q0] : 0 ≤ 1+2*q) (sub_nonneg.mpr h)]

theorem vpos : 0 < v := by
  have hq := p.q0
  exact pos_of_mul_pos_right (by linarith [p.right] : 0 < (1+2*q)*v) (by positivity)

private theorem vneg : delta q (-v) < 0 := by
  have hu := sub_pos.mpr p.small
  unfold delta
  rw [show 1+ -v=1-v by ring,sub_neg,div_lt_div_iff₀ hu (sq_pos_of_pos hu)]
  nlinarith only [mul_pos hu (sub_pos.mpr p.right)]

theorem variational : StrictAntiOn (divided q v) (Ioi 0) := by
  intro a ha b hb hab
  have ha' : 0 < 1+a := by linarith [show 0 < a from ha]
  have hb' : 0 < 1+b := by linarith [show 0 < b from hb]
  have hv := sub_pos.mpr p.small
  have hn := neg_pos.mpr p.vneg
  have hi : 1/((1-v)*(1+b)^2) < 1/((1-v)*(1+a)^2) := by gcongr
  have ht : (-delta q (-v))/(1+b) ≤ (-delta q (-v))/(1+a) := by gcongr
  unfold divided
  simpa only [neg_div,sub_eq_add_neg] using add_lt_add_of_lt_of_le hi ht
end Wall

theorem Row.lever (G : Row q A w M m d S) (hv : v < 1) :
    Reads (weight q w (linear v)) (m+v*M) ∧
    Reads (moment q w (linear v) (divided q v)) (d-delta q (-v)*M) := by
  constructor
  · rw [show m+v*M=1*m+v*M by ring]
    apply G.ave.linear G.nrm
    intro y _; unfold weight first mass linear; ring
  rw [show d-delta q (-v)*M=1*d+(-delta q (-v))*M by ring]
  apply G.smooth.linear G.nrm
  intro y hy
  unfold moment weight ChamberLoopBarrier.moment mass
  rw [mul_assoc (r q y * w y),identity hv hy]
  ring


namespace Wall
variable (p : Wall q A α β θ v)
include p

theorem coeff : 0 < dminus q A ∧ 0 < dA q A ∧ 0 < Kv q A v ∧
    dA q A*Kv q A v < A/(1-q) := by
  have hq := p.q0
  have hu := p.q1
  have hv := p.vpos
  have ha := p.A2
  have hk : 0 < 1-q := by linarith
  have ht : 0 < 1-2*q := by linarith
  have hp : 0 < A := by linarith
  have hz : 0 < (1-2*q)*A-2*q*v := by
    nlinarith only [mul_pos ht (sub_pos.mpr ha),mul_pos hq (sub_pos.mpr p.small),hu]
  have hl : 0 < Kv q A v := by unfold Kv; positivity
  have hD : 0 < dminus q A := by
    unfold dminus
    rw [sub_pos,div_lt_div_iff₀ (by positivity) (by positivity)]
    have h : 1+q < A*(1-q) := by nlinarith only [mul_pos hk (sub_pos.mpr ha),hu]
    nlinarith only [mul_pos hq (sub_pos.mpr h)]
  have hD' : dminus q A ≤ dA q A := by unfold dminus dA; gcongr <;> linarith
  refine ⟨hD,hD.trans_le hD',hl,?_⟩
  have hY : Kv q A v ≤ v*(1-2*q)/A := by
    unfold Kv
    calc
      _ ≤ v*((1-2*q)*A)/A^2 := by
        gcongr
        · linarith [mul_pos hq hv]
        linarith
      _ = _ := by field_simp
  have hY' : v*(1-2*q) < q*A := by
    have ht' : 2*(1-2*q) < (A-1)*(1+2*q) := by nlinarith only [p.Asize]
    nlinarith only [p.left,mul_lt_mul_of_pos_right ht' hv]
  have hDA : dA q A ≤ A/(q*(1-q)) := by unfold dA; exact sub_le_self _ (by positivity)
  calc
    _ ≤ (A/(q*(1-q)))*(v*(1-2*q)/A) := mul_le_mul hDA hY hl.le (by positivity)
    _ = v*(1-2*q)/(q*(1-q)) := by field_simp
    _ < _ := (div_lt_div_iff₀ (by positivity) hk).mpr (by
      nlinarith only [mul_lt_mul_of_pos_right hY' hk])

theorem exceeds : β*dminus q A*divided q v A < b₁ q A α β θ := by
  have hq := p.q0
  have hk : 0 < 1-q := by linarith [p.q1]
  have ht : 0 < A-1 := by linarith [p.A2]
  have ha : 0 < A := by linarith
  have hv := p.vpos
  let T := A*(A-1)/q+2*A/(1+q)
  have hc : 0 ≤ T*(θ-β*fval q A) :=
    mul_nonneg (by unfold T; positivity) (sub_nonneg.mpr p.slope)
  have hi := p.coeff.2.2.2
  have hpos : 0 < A/(1-q)+2/(1+q)-dA q A*Kv q A v := by
    have he : 0 < 2/(1+q) := by positivity
    linarith only [hi,he]
  have he : A*b₁ q A α β θ+c₁ q A α β θ-β*dminus q A*delta q A =
      T*(θ-β*fval q A)+α*(A/(1-q)+2/(1+q)) := by
    unfold T b₁ c₁ dminus delta fval
    field_simp
    ring
  have hy := identity (q := q) p.small ha
  unfold linear at hy
  apply lt_of_mul_lt_mul_left _ (add_pos ha hv).le
  nlinarith only [he,p.collision,hc,mul_pos p.a0 hpos,congrArg (fun t => β*dminus q A*t) hy]

end Wall


/-- Multiplication by the total mass removes all ratios from the
    common first pressure identity. -/
def Identity (q A α β θ M m d S : ℝ) : Prop :=
  b₁ q A α β θ*m+c₁ q A α β θ*M=β*dminus q A*d+α*dA q A*S

private theorem Identity.diff (U : Identity q A α β θ M m d S) {N u e T : ℝ}
    (H : Identity q A α β θ N u e T) (a b : ℝ) :
    Identity q A α β θ (a*M-b*N) (a*m-b*u) (a*d-b*e) (a*S-b*T) := by
  unfold Identity at *
  nlinarith only [congrArg (fun x : ℝ => a*x) U,congrArg (fun x : ℝ => b*x) H]

theorem Wall.balance (p : Wall q A α β θ v) (H : Identity q A α β θ M m d S) :
    α*dA q A*(S-Kv q A v*M)=
      b₁ q A α β θ*(m+v*M)-β*dminus q A*(d-delta q (-v)*M) := by
  unfold Identity at H
  nlinarith only [H,congrArg (fun x : ℝ => x*M) p.collision]

/-- For a single switch at n>A and pole value S>Kv, the loop
    pressure with the linear weight y+v is strictly positive. -/
theorem loop_mean (p : Wall q A α β θ v) (G : Row q A w 1 m d S)
    (H : Identity q A α β θ 1 m d S) (hS : Kv q A v < S) (hn : A < n)
    (hi : ∀ y ∈ Ioc 0 n, 0 ≤ w y) (ho : ∀ y ∈ Ioi n, w y ≤ 0)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ n) (hp : ∀ y ∈ Ioo a b, 0 < w y) :
    0 < m+v := by
  obtain ⟨hI,hJ⟩ := G.lever p.small
  have hP (y : ℝ) (hy : y ∈ Ioi 0) : 0 < linear v y := add_pos hy p.vpos
  have he := single hI.1 hJ.1 p.variational hP hi ho ha hab hb hp
  rw [hI.2,hJ.2,mul_one,mul_one] at he
  have ha0 : 0 < A := by linarith [p.A2]
  have hmn := p.variational ha0 (ha0.trans hn) hn
  obtain ⟨hd,hA,_,_⟩ := p.coeff
  have hpos := mul_pos (mul_pos p.a0 hA) (sub_pos.mpr hS)
  have hf := mul_pos p.b0 hd
  have hb1 := (mul_lt_mul_of_pos_left hmn hf).trans p.exceeds
  have hz := p.balance H
  simp only [mul_one] at hz
  apply pos_of_mul_pos_right _ (sub_pos.mpr hb1).le
  nlinarith only [hpos,hz,mul_lt_mul_of_pos_left he hf]

/-- The normalization by y+v has nonnegative residual mass when
    the outer mean is smaller. Either strict test orders the pressure. -/
theorem weighted (p : Wall q A α β θ v) (G : Row q A w M m d S)
    (H : Identity q A α β θ M m d S) (T : Pattern A n w)
    (h0 : m+v*M=0) (hm : 0 ≤ M) : S < Kv q A v*M := by
  obtain ⟨hI,hJ⟩ := G.lever p.small
  have hP (y : ℝ) (hy : y ∈ Ioi 0) : 0 < linear v y := add_pos hy p.vpos
  have hmono : MonotoneOn (linear v) (Ioi 0) := fun _ _ _ _ h => add_le_add h le_rfl
  have hB : Balance q A w (linear v) (divided q v) :=
    ⟨p.q0,by linarith [p.q1],hP,hmono,p.variational,hI.1,hI.2.trans h0,hJ.1,G.reg.1⟩
  obtain ⟨h1,h2,h3,_⟩ := p.coeff
  rcases dichotomy hB T with hk | hj
  · rw [G.reg.2] at hk
    linarith only [hk,mul_nonneg h3.le hm]
  rw [hJ.2] at hj
  have hv := p.balance H
  rw [h0,mul_zero,zero_sub] at hv
  apply sub_neg.mp
  apply neg_of_mul_neg_right _ (mul_pos p.a0 h2).le
  rw [hv]
  exact neg_neg_of_pos (mul_pos (mul_pos p.b0 h1) hj)


variable {o : ℝ → ℝ} {μ e T : ℝ}

/-- Rank calculation with unit-mass inputs at the orbit and loop.
    Each normalization has its own switches and the same final n. -/
theorem lever_order (p : Wall q A α β θ v)
    (di : Row q A o 1 μ e T) (do' : Row q A w 1 m d S)
    (hi : Identity q A α β θ 1 μ e T) (ho : Identity q A α β θ 1 m d S)
    (hT : Kv q A v < T) (hμ : 0 < μ+v) (hm : 0 < m+v)
    (s₁ : Pattern A n (combo w o 1 1))
    (s₂ : Pattern A n (combo w o (1/(m+v)) (1/(μ+v)))) :
    (S-Kv q A v)/(m+v) < (T-Kv q A v)/(μ+v) := by
  rcases le_total μ m with h | h
  · have hR := do'.diff di 1 1
    simp only [one_mul,sub_self] at hR
    have hz := unweighted p.q0 (by linarith [p.q1]) hR s₁ (sub_nonneg.mpr h)
    rw [div_lt_div_iff₀ hm hμ]
    nlinarith only [mul_pos hμ (show 0 < T-S by linarith only [hz]),
      mul_nonneg (sub_pos.mpr hT).le (sub_nonneg.mpr h)]
  let x := 1/(m+v)
  let y := 1/(μ+v)
  have hxy : 0 ≤ x*1-y*1 := by
    unfold x y
    rw [mul_one,mul_one,sub_nonneg,div_le_div_iff₀ hμ hm]
    linarith
  have h0 : x*m-y*μ+v*(x*1-y*1) = 0 := by
    unfold x y
    field_simp
    ring
  have hz := weighted p (do'.diff di x y) (ho.diff hi x y) s₂ h0 hxy
  unfold x y at hz
  simp only [div_eq_mul_inv] at hz ⊢
  nlinarith only [hz]


def det (bi bo bn μ m v : ℝ) := (μ+v)*(bo-bn)-(m+v)*(bi-bn)

/-- The first column of the response matrix is minus the Y response,
    the second is the ordinate mean, the third is one. Rows are
    orbit, loop, minimum in that order. -/
theorem directions {bi bo bn : ℝ} (hμ : 0 < μ+v) (hm : 0 < m+v)
    (he : (bo-bn)/(m+v) < (bi-bn)/(μ+v)) :
    det bi bo bn μ m v < 0 ∧
    ∃ s : ℝ, 0 < s ∧ ∀ z : ℝ, |z| < s → ∃ t j : ℝ,
      -bi+t*μ+j=0 ∧ 0 < -bo+t*m+j ∧ -bn-t*v+j=z := by
  have hd : det bi bo bn μ m v < 0 := by
    unfold det
    nlinarith only [(div_lt_div_iff₀ hm hμ).mp he]
  have hpos : 0 < 1+|m-μ| := by positivity
  refine ⟨hd,-det bi bo bn μ m v/(1+|m-μ|),div_pos (neg_pos.mpr hd) hpos,?_⟩
  intro z hz
  have hi : z*(m-μ) < -det bi bo bn μ m v := by
    have h := le_abs_self (z*(m-μ))
    rw [abs_mul] at h
    nlinarith only [h,abs_nonneg z,(lt_div_iff₀ hpos).mp hz]
  let t := (bi-bn-z)/(μ+v)
  have heq : t*(μ+v)=bi-bn-z := div_mul_cancel₀ _ hμ.ne'
  refine ⟨t,bi-t*μ,by ring,?_,by linarith only [heq]⟩
  apply pos_of_mul_pos_left _ hμ.le
  unfold det at hi
  nlinarith only [hi,congrArg (fun x : ℝ => (m-μ)*x) heq]

/-- Simultaneous motion through either side of the double zero.
    The coefficients bi,bo,bn are the normalized Y responses. -/
theorem simultaneous (p : Wall q A α β θ v)
    (di : Row q A o 1 μ e T) (do' : Row q A w 1 m d S)
    (hi : Identity q A α β θ 1 μ e T) (ho : Identity q A α β θ 1 m d S)
    (hT : Kv q A v < T) (hS : Kv q A v < S) (hμ : 0 < μ)
    (hn : A < n) (hl : ∀ y ∈ Ioc 0 n, 0 ≤ w y) (hr : ∀ y ∈ Ioi n, w y ≤ 0)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ n) (hp : ∀ y ∈ Ioo a b, 0 < w y)
    (hpatterns : ∀ x y : ℝ, 0 < x → 0 < y → Pattern A n (combo w o x y))
    (b₀ c₀ : ℝ) (hc : 0 < c₀) :
    let bi := b₀+c₀*T
    let bo := b₀+c₀*S
    let bn := b₀+c₀*Kv q A v
    det bi bo bn μ m v < 0 ∧
    ∃ s : ℝ, 0 < s ∧ ∀ z : ℝ, |z| < s → ∃ t j : ℝ,
      -bi+t*μ+j=0 ∧ 0 < -bo+t*m+j ∧ -bn-t*v+j=z := by
  intro bi bo bn
  have hm := loop_mean p do' ho hS hn hl hr ha hab hb hp
  have hmu := add_pos hμ p.vpos
  have he := lever_order p di do' hi ho hT hmu hm (hpatterns 1 1 one_pos one_pos)
    (hpatterns _ _ (one_div_pos.mpr hm) (one_div_pos.mpr hmu))
  apply directions hmu hm
  rw [div_lt_div_iff₀ hm hmu] at he ⊢
  unfold bi bo bn
  nlinarith only [mul_lt_mul_of_pos_left he hc]

end ChamberAscent
