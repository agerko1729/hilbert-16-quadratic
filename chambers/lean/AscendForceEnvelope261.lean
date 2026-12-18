/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- A coefficient bound on the linear tails and the section pole. -/
import AscendFlightBound261
open Set FourCycles FourCycles.Saddle
open ChamberFlightTail (inc)
noncomputable section
namespace ChamberForceEnvelope

variable {p : Params} {x y t : ℝ}

structure Sector (p : Params) : Prop where
  A : 0 < p.A
  q : 0 < p.q
  top : p.q<1

def V (p : Params) := 1+2/p.A
def U (p : Params) := V p*(1+(1+p.A)/p.q)
def key (p : Params) := 1+(1+p.A)*V p^2
def right (p : Params) := -p.k*p.C
def B (p : Params) := max |p.γ| |right p|
def K (p : Params) := 1+B p*|F p p.A| + |p.θ| * U p + |p.β| + |p.α| *key p
def scale (t : ℝ) := max 1 (1/Real.sqrt t)

theorem unit (t : ℝ) : 1 ≤ scale t := le_max_left _ _
theorem radius (t : ℝ) : 1/Real.sqrt t ≤ scale t := le_max_right _ _
theorem Bpos (p : Params) : 0 ≤ B p := (abs_nonneg _).trans (le_max_left _ _)

namespace Sector
variable (h : Sector p)
include h

theorem range : p.saddleRange := p.saddleRange_of_positive h.A h.q h.top
theorem k : 0 < p.k := sub_pos.mpr h.top
theorem ktop : p.k ≤ 1 := by unfold Params.k;linarith only [h.q]
theorem Vpos : 1 ≤ V p := by
  unfold V
  exact le_add_of_nonneg_right (div_nonneg (by norm_num) h.A.le)
theorem Upos : 1+p.A ≤ U p := by
  have ha : 0 < 1+p.A := by linarith only [h.A]
  have hu : 1+p.A ≤ (1+p.A)/p.q := (le_div_iff₀ h.q).mpr (mul_le_of_le_one_right ha.le h.top.le)
  unfold U
  exact (show 1+p.A ≤ 1+(1+p.A)/p.q by linarith only [hu]).trans
    (le_mul_of_one_le_left (by linarith only [hu,ha]) h.Vpos)
theorem key_pos : 0 < key p := by unfold key;have := h.A;positivity
theorem enlarges : 0 < K p := by
  have hu : 0 < U p := by linarith only [h.A,h.Upos]
  have hk := h.key_pos
  have hb := Bpos p
  unfold K;positivity

theorem power (hx : 0 < x) : S p x ≤ 1+x := by
  unfold S
  rcases le_total x 1 with hm|hm
  · linarith only [Real.rpow_le_one hx.le hm h.k.le,hx]
  have he := Real.rpow_le_rpow_of_exponent_le hm h.ktop
  rw [Real.rpow_one] at he
  linarith only [he]

theorem unit_J (hx : 0 < x) : |J p x| ≤ 1 := by
  have hv := S_pos p hx
  have he : 0 < 1+x := by positivity
  unfold J
  rw [abs_of_pos (div_pos hv he)]
  exact (div_le_one he).mpr (h.power hx)

theorem one (hx : p.A/2 ≤ x) : 1+x ≤ V p*x := by
  unfold V
  have ha := h.A
  field_simp
  linarith only [hx]

def radial (p : Params) (x : ℝ) := (1+x)*S p x/x^3

theorem cubic (hx : p.A/2 ≤ x) : radial p x ≤ V p^4 := by
  have hp : 0 < x := by linarith only [h.A,hx]
  have hu := h.one hx
  have hc := h.power hp
  have hv : 0 < V p := zero_lt_one.trans_le h.Vpos
  have hd : 1 ≤ V p^2*x := by
    linarith only [hu,hp,mul_le_mul_of_nonneg_right h.Vpos (mul_pos hv hp).le]
  apply (div_le_iff₀ (by positivity : 0 < x^3)).mpr
  linarith only [mul_le_mul hu (hc.trans hu) (S_pos p hp).le (mul_pos hv hp).le,
    mul_le_mul_of_nonneg_left hd (show 0 ≤ V p^2*x^2 by positivity)]
end Sector


namespace Sector
variable (h : Sector p)
include h

theorem square (hx : p.A/2 ≤ x) : height p x ≤ V p^4*(x-p.A)^2 := by
  let T := fun t => V p^4*(t-p.A)^2-height p t
  have he (t : ℝ) (ht : p.A/2 ≤ t) : HasDerivAt T ((t-p.A)*(2*V p^4-radial p t)) t := by
    have h₀ : 0 < t := by linarith only [h.A,ht]
    have hd := ((((hasDerivAt_id' t).sub_const p.A).fun_pow 2).const_mul (V p^4)).fun_sub
        (height_derivative p h.range h₀)
    refine hd.congr_deriv ?_
    unfold radial heightD;norm_num;ring
  have hm (t : ℝ) (ht : p.A/2 ≤ t) : 0 ≤ 2*V p^4-radial p t := by
    linarith only [h.cubic ht,show 0 ≤ V p^4 by positivity]
  have ha : p.A/2 ≤ p.A := by linarith only [h.A]
  have hi : T p.A=0 := by simp [T,height_zero]
  have hz : T p.A ≤ T x := by
    rcases le_total p.A x with hr|hr
    · apply inc hr (fun _ ht => (he _ (ha.trans ht.1)).continuousAt.continuousWithinAt)
      intro t ht
      exact ⟨_,he t (ha.trans ht.1.le),mul_nonneg (sub_nonneg.mpr ht.1.le) (hm _ (ha.trans ht.1.le))⟩
    apply neg_le_neg_iff.mp
    apply inc (V:= -T) hr (fun _ ht => (he _ (hx.trans ht.1)).neg.continuousAt.continuousWithinAt)
    intro t ht
    exact ⟨_,(he t (hx.trans ht.1.le)).neg,neg_nonneg.mpr
       (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.2.le) (hm _ (hx.trans ht.1.le)))⟩
  rw [hi] at hz
  exact sub_nonneg.mp hz

theorem gap (hx : 0 < x) (he : x ≠ p.A) : 1 ≤ V p^2*scale (height p x)*|x-p.A| := by
  let a := height p x
  have hp := h.A
  have ha : 0 < a := height_pos p h.range hx he
  have hv := Real.sqrt_pos.2 ha
  have hr : 0 < |x-p.A| := abs_pos.mpr (sub_ne_zero.mpr he)
  have ht := h.Vpos
  have hu := unit a
  rcases le_total (p.A/2) x with hm|hm
  · have hc : Real.sqrt a ≤ V p^2*|x-p.A| := by
      refine (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
      rw [mul_pow,sq_abs,←pow_mul]
      exact h.square hm
    have hs := (div_le_iff₀ hv).mp (radius a)
    linarith only [hs,mul_le_mul_of_nonneg_left hc (zero_le_one.trans hu)]
  have hs : p.A/2 ≤ |x-p.A| := by linarith only [hm,neg_le_abs (x-p.A)]
  have hc := h.one (le_refl (p.A/2))
  calc
    _ ≤ V p*(p.A/2) := by linarith only [hp,hc]
    _ ≤ V p^2*scale a*|x-p.A| := by
      gcongr
      nlinarith only [ht,mul_le_mul_of_nonneg_left hu (sq_nonneg (V p))]
end Sector


namespace Sector
variable (h : Sector p)
include h

theorem pole_bound (hx : 0 < x) (he : x ≠ p.A) :
    |pole p x| ≤ key p*scale (height p x) := by
  have hu := h.gap hx he
  have ht := unit (height p x)
  have hr : 0 < |x-p.A| := abs_pos.mpr (sub_ne_zero.mpr he)
  have ha := h.A
  unfold key pole
  rw [abs_div,abs_of_pos (S_pos p hx),div_le_iff₀ hr]
  linarith only [h.power hx,mul_le_mul_of_nonneg_left hu (show 0 ≤ 1+p.A by positivity),
    le_abs_self (x-p.A),mul_le_mul_of_nonneg_right ht hr.le]

theorem large (he : p.A ≤ x) : |S p x+p.k*F p x| ≤ U p := by
  have ha := h.A
  have hq := h.q
  have hk := h.k
  have hx := ha.trans_le he
  have hv := S_pos p hx
  have hu : S p x+p.k*F p x=p.k*(S p x/x)*((1-p.A)/p.q-p.A/((1+p.q)*x)) := by
    unfold F Saddle.K
    field_simp;ring
  have hm : p.k*(S p x/x) ≤ V p := by
    apply le_trans (mul_le_of_le_one_left (div_pos hv hx).le h.ktop)
    exact (div_le_iff₀ hx).mpr ((h.power hx).trans (h.one (by linarith only [he,ha])))
  have hc : p.A/((1+p.q)*x) ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    linarith only [he,mul_pos hq hx]
  have hn : |(1-p.A)/p.q-p.A/((1+p.q)*x)| ≤ 1+(1+p.A)/p.q := by
    have hf := abs_sub ((1-p.A)/p.q) (p.A/((1+p.q)*x))
    rw [abs_div,abs_of_pos hq,abs_of_pos (by positivity : 0 < p.A/((1+p.q)*x))] at hf
    have ht : |1-p.A| ≤ 1+p.A := by rw [abs_le];constructor <;> linarith only [ha]
    linarith only [hf,hc,div_le_div_of_nonneg_right ht hq.le]
  rw [hu,abs_mul,abs_of_pos (mul_pos hk (div_pos hv hx))]
  exact mul_le_mul hm hn (abs_nonneg _) (zero_le_one.trans h.Vpos)
end Sector


def Fits (p : Params) (b y : ℝ) := |W p y-b*height p y| ≤ K p*scale (height p y)
namespace Sector
variable (h : Sector p)
include h

theorem fits (hx : 0 < x) (he : x ≠ p.A) {b z : ℝ}
    (hb : |b| ≤ B p) (hz : |z| ≤ U p)
    (hu : W p x-b*height p x= -b*F p p.A-p.θ*z+p.β*J p x+p.α*pole p x) :
    Fits p b x := by
  let r := scale (height p x)
  have hr := unit (height p x)
  have hU := (abs_nonneg _).trans hz
  have hB := Bpos p
  let a := -b*F p p.A
  let u := p.θ*z
  let v := p.β*J p x
  let t := p.α*pole p x
  have ha : |a| ≤ B p*|F p p.A| := by
    unfold a;rw [abs_mul,abs_neg];gcongr
  have h₀ : |u| ≤ |p.θ| *U p := by unfold u;rw [abs_mul];gcongr
  have h₁ : |v| ≤ |p.β| := by
    unfold v;rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (h.unit_J hx)
  have h₂ : |t| ≤ |p.α| *(key p*r) := by
    unfold t;rw [abs_mul];exact mul_le_mul_of_nonneg_left (h.pole_bound hx he) (abs_nonneg _)
  have h₃ : 0 ≤ B p*|F p p.A| + |p.θ| *U p + |p.β| := by positivity
  unfold Fits
  rw [hu]
  change |a-u+v+t| ≤ K p*r
  unfold K
  linarith only [ha,h₀,h₁,h₂,abs_sub a u,abs_add_le (a-u) v,abs_add_le (a-u+v) t,
    le_mul_of_one_le_right h₃ hr,hr]

theorem left (hx : 0 < x) (hy : x < p.A) : Fits p p.γ x := by
  have hu : |S p x| ≤ U p := by
    rw [abs_of_pos (S_pos p hx)]
    linarith only [h.power hx,h.Upos,hy]
  apply h.fits hx hy.ne (le_max_left _ _) hu
  rw [height_eq p (by linarith only [h.q]),
     force_regular p h.A h.k.ne' h.q.ne' (by linarith only [h.q]) h.range.2.2.2 hx hy.ne]
  ring

theorem exterior (hy : p.A < x) : Fits p (right p) x := by
  have hx := h.A.trans hy
  apply h.fits hx hy.ne' (le_max_right _ _) (h.large hy.le)
  have hk := h.k
  rw [height_eq p (by linarith only [h.q]),
     force_regular p h.A hk.ne' h.q.ne' (by linarith only [h.q]) h.range.2.2.2 hx hy.ne',theta_eq]
  unfold right;field_simp;ring
end Sector


open ChamberFlightTail (par Low initial)
open FourCycles.Excursion (Flight)
variable {c d a b M E : ℝ} {f g : ℝ → ℝ}

def Covers (p : Params) (f : Flight g) (a : ℝ) :=
    |a| ≤ B p ∧ ∀ x ∈ Ioo 0 f.h, |g x-a*x| ≤ K p*scale x
def start (p : Params) (a b c d : ℝ) := 1+K p/min (par c-a) (b-par d)
def bound (p : Params) (M : ℝ) := (B p*M+K p)*Real.sqrt M

theorem large_one (hx : 1 ≤ x) : scale x=1 := by
  have hh : 1 ≤ Real.sqrt x := by
    conv_lhs => rw [←Real.sqrt_one]
    exact Real.sqrt_le_sqrt hx
  exact max_eq_left ((div_le_one (zero_lt_one.trans_le hh)).mpr hh)

theorem envA (hp : Sector p) (s : Flights p) : Covers p s.i p.γ := by
  refine ⟨le_max_left _ _,fun x hx => ?_⟩
  obtain ⟨hl,ha,he⟩ := s.left _ (Ioo_subset_Ioc_self hx)
  have hu := hp.left hl ha
  rwa [Fits,he] at hu

theorem envB (hp : Sector p) (s : Flights p) : Covers p s.e (right p) := by
  refine ⟨le_max_right _ _,fun x hx => ?_⟩
  obtain ⟨ha,he⟩ := s.right _ (Ioo_subset_Ioc_self hx)
  have hu := hp.exterior ha
  rwa [Fits,he] at hu


theorem low (hp : Sector p) (s : Flight f) (h : Covers p s a) (hm : 1 ≤ M) :
    ChamberFlightBound.base M (bound p M) s := by
  intro x hx
  have ht := hx.1
  have hz := hx.2.trans_le (min_le_left _ _)
  have hw := h.2 _ ⟨ht,hx.2.trans_le (min_le_right _ _)⟩
  have hb := Bpos p
  have he : |a*x| ≤ B p*M := by rw [abs_mul,abs_of_pos ht];exact mul_le_mul h.1 hz.le ht.le hb
  have hB : 0 ≤ B p*M := mul_nonneg hb (zero_le_one.trans hm)
  have h₀ := hp.enlarges
  have hs := Real.sqrt_pos.2 ht
  have hh : 1 ≤ Real.sqrt M := by
    rw [←Real.sqrt_one]
    exact Real.sqrt_le_sqrt hm
  have ha : scale x ≤ Real.sqrt M/Real.sqrt x := by
    unfold scale
    exact max_le ((one_le_div hs).mpr (Real.sqrt_le_sqrt hz.le)) (div_le_div_of_nonneg_right hh hs.le)
  have hi : |f x| ≤ (B p*M+K p)*scale x := by
    have hl := abs_add_le (f x-a*x) (a*x)
    rw [sub_add_cancel] at hl
    linarith only [hw,he,hl,le_mul_of_one_le_right hB (unit x)]
  unfold bound
  rw [mul_div_assoc]
  exact hi.trans (mul_le_mul_of_nonneg_left ha (add_nonneg hB h₀.le))


structure Gap (a b c d : ℝ) : Prop where
  inner : Low c
  outer : Low d
  lift : c<d
  lower : a<par c
  upper : par d<b

theorem begin_pos (hp : Sector p) (h : Gap a b c d) : 1 < start p a b c d := by
  exact lt_add_of_pos_right 1 (div_pos hp.enlarges (lt_min (sub_pos.mpr h.lower) (sub_pos.mpr h.upper)))

theorem both (hp : Sector p) (h : Gap a b c d) {u : Flight f} {v : Flight g}
    (hu : Covers p u a) (hv : Covers p v b) :
    let M := start p a b c d
    ChamberFlightBound.Range u v M (bound p M) c d := by
  let J := min (par c-a) (b-par d)
  have hj : 0 < J := lt_min (sub_pos.mpr h.lower) (sub_pos.mpr h.upper)
  let M := start p a b c d
  have hm : 1 < M := begin_pos hp h
  have hd (x : ℝ) (hx : M<x) : K p < J*x := by
    have hx' : K p/J < x := by change 1+K p/J < x at hx;linarith only [hx]
    linarith only [(div_lt_iff₀ hj).mp hx']
  have hf := hp.enlarges
  have hB := Bpos p
  refine ⟨zero_lt_one.trans hm,show 0 < bound p M by unfold bound;positivity,h.inner,h.outer,h.lift,
    low hp u hu hm.le,low hp v hv hm.le,?_,?_⟩
  · intro x hx
    have h' := hm.trans hx.1
    have ht := zero_lt_one.trans h'
    have he := hu.2 x ⟨ht,hx.2⟩
    rw [large_one h'.le,mul_one,abs_le] at he
    have hv : J*x ≤ (par c-a)*x := mul_le_mul_of_nonneg_right (min_le_left _ _) ht.le
    linarith only [he.2,hv,hd x hx.1]
  intro x hx
  have h' := hm.trans hx.1
  have ht := zero_lt_one.trans h'
  have he := hv.2 x ⟨ht,hx.2⟩
  rw [large_one h'.le,mul_one,abs_le] at he
  have hu : J*x ≤ (b-par d)*x := mul_le_mul_of_nonneg_right (min_le_right _ _) ht.le
  linarith only [he.1,hu,hd x hx.1]

end ChamberForceEnvelope
