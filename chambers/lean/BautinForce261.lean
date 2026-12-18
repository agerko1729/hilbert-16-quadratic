import FourCycles.CommonWidths
import FourCycles.PairShape

/-!
At a third-order section, an equal-force pair would yield first
an equal-slope pair at equal height and then, pairing by slope,
two equal rates. The last equality contradicts a factorization.
We use the physical periodic solutions of the pinned development.
-/ 
namespace Chambers.Bautin.Comparison
noncomputable section

open FourCycles FourCycles.Saddle Set

/-- Rolle's theorem between a paired level and the extremum. -/
theorem paired_rolle (v : Peak) {g gd : ℝ → ℝ}
    (diff : ∀ y, 0 < y → HasDerivAt g (gd y) y)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (he : v.U x = v.U y) (hg : g x = g y) :
    ∃ l r, 0 < l ∧ l < v.b ∧ v.b < r ∧ v.U l = v.U r ∧
      gd l * v.D r = gd r * v.D l := by
  obtain ⟨s,hz⟩ := v.pair_of_eq hx hxy he
  let h := fun t => g t-g (v.partner t)
  let hd := fun t => gd t-gd (v.partner t)*(v.D t/v.D (v.partner t))
  have dh (t : ℝ) (ht : t ∈ Ioc v.b y) : HasDerivAt h (hd t) t := by
    have a := s.shrink ht
    exact (diff t (v.pos.trans ht.1)).sub
      ((diff _ a.left.1).comp t a.dpartner)
  have ch : ContinuousOn h (Icc v.b y) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hp
    · have hc := (diff _ v.pos).continuousAt
      exact hc.continuousWithinAt.sub (hc.comp_continuousWithinAt_of_eq
        (s.cont _ ht) v.partner_b)
    exact (dh t ⟨hp,ht.2⟩).continuousAt.continuousWithinAt
  have hi : h v.b = h y := by simp [h,hz,hg]
  obtain ⟨r,hr,hh⟩ := exists_hasDerivAt_eq_slope h hd s.right ch
    (fun t ht => dh t ⟨ht.1,ht.2.le⟩)
  have a := s.shrink ⟨hr.1,hr.2.le⟩
  refine ⟨_,r,a.left.1,a.left.2,a.right,a.eqn,?_⟩
  rw [hi,sub_self,zero_div] at hh
  have hn := (v.rises _ a.left).ne'
  unfold hd at hh
  rw [←mul_div_assoc,sub_eq_zero,eq_div_iff hn] at hh
  exact hh.symm

variable (p : Params)

def phi (y : ℝ) := (z y)^2 * (z y - 3*p.p/2)
def unitPart (y : ℝ) := J p y - p.f p.p * S p y
def rate (y : ℝ) := y^4/((1+y)^5*S p y)
def shape (y : ℝ) := (z y)^2*(1-z y)

private theorem rate_pos (y : ℝ) (hy : 0 < y) : 0 < rate p y := by
  have := S_pos p hy
  unfold rate
  positivity

private theorem u_deriv (hp : p.saddleRange) (hm : p.p = p.pStar)
    (y : ℝ) (hy : 0 < y) :
    HasDerivAt (unitPart p) (phi p y/(1+p.A)*heightD p y) y := by
  refine ((J_deriv p hy).sub ((S_deriv p hy).const_mul (p.f p.p))).congr_deriv ?_
  have ha := hp.1
  have hk := hp.2.1
  have hq : p.q = 1-p.k := by unfold Params.k; ring
  have hv : 3*p.p/2 = 1+p.k-p.p := by rw [hm];unfold Params.pStar;ring
  unfold Jd Sd phi
  rw [hv,hq]
  unfold Params.f heightD z Params.p
  field_simp
  ring

private theorem phi_deriv (hp : p.saddleRange) (y : ℝ) (hy : 0 < y) :
    HasStrictDerivAt (phi p) (3/(1+p.A)*rate p y*heightD p y) y := by
  have hz : HasStrictDerivAt z (1/(1+y)^2) y := by
    let D := fun a : ℝ => 1/(1+a)^2
    change HasStrictDerivAt z (D y) y
    refine hasStrictDerivAt_of_hasDerivAt_of_continuousAt ?_ ?_
    · filter_upwards [eventually_gt_nhds hy] with a h
      exact z_deriv h
    exact continuousAt_const.div ((continuousAt_const.add continuousAt_id).pow 2)
      (by positivity)
  have hd := (hz.pow 2).mul (hz.sub_const (3*p.p/2))
  have ha := hp.1
  have hs := S_pos p hy
  convert! hd using 1
  simp only [Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  unfold heightD rate Params.p z
  field_simp
  ring

private def grounded (hp : p.saddleRange) : Peak where
  b := p.A
  pos := hp.1
  U := fun y => -height p y
  D := fun y => -heightD p y
  smooth := fun _ h => (height_strict_derivative p hp h).neg
  rises := fun _ h => neg_pos.mpr (heightD_left p h.1 h.2)
  falls := fun _ h => neg_neg_of_pos (heightD_right p (hp.1.trans h) h)

private def slopePeak (hp : p.saddleRange) : Peak where
  b := p.A
  pos := hp.1
  U := fun y => -phi p y
  D := fun y => -(3/(1+p.A)*rate p y*heightD p y)
  smooth := fun y h => (phi_deriv p hp y h).neg
  rises := fun y h => neg_pos.mpr (mul_neg_of_pos_of_neg
    (mul_pos (by have := hp.1;positivity) (rate_pos p y h.1)) (heightD_left p h.1 h.2))
  falls := fun y h => neg_neg_of_pos (mul_pos
    (mul_pos (by have := hp.1;positivity) (rate_pos p y (hp.1.trans h)))
    (heightD_right p (hp.1.trans h) h))

theorem factors (y : ℝ) (hy : 0 < y) :
    (rate p y)^3 = (shape y)^5 * y^(2-3*p.k) := by
  have he : y^(3*p.k) = (S p y)^3 := by
    rw [mul_comm,Real.rpow_mul hy.le]
    norm_num [S]
  rw [Real.rpow_sub hy,he,Real.rpow_two]
  unfold rate shape z
  have hs := S_pos p hy
  field_simp
  ring

theorem rate_injective (hm : p.p = p.pStar) (hk : p.k ≠ 2/3)
    {l r : ℝ} (hl : 0 < l) (h : l < r) (he : phi p l = phi p r) :
    rate p l ≠ rate p r := by
  have hr := hl.trans h
  have a := z_mem hl
  have b := z_mem hr
  have hd : (z l)^2 < (z r)^2 := by
    exact pow_lt_pow_left₀ (z_order hl h) a.1.le (by decide)
  have u : 0 < shape l := mul_pos (sq_pos_of_pos a.1) (sub_pos.mpr a.2)
  have v : 0 < shape r := mul_pos (sq_pos_of_pos b.1) (sub_pos.mpr b.2)
  have H : 5*(shape r-shape l) = (2-3*p.k)*((z r)^2-(z l)^2) := by
    unfold phi at he
    rw [hm,Params.pStar] at he
    unfold shape
    linear_combination 5 * he
  intro eq
  have hh := congrArg (fun a : ℝ => a^3) eq
  change rate p l ^ 3 = rate p r ^ 3 at hh
  rw [factors p l hl,factors p r hr] at hh
  rcases lt_or_gt_of_ne hk with t | t
  · have ht : 0 < 2-3*p.k := by linarith
    have hh' : shape l < shape r := by linarith only [H,mul_pos ht (sub_pos.mpr hd)]
    exact (mul_lt_mul (pow_lt_pow_left₀ hh' u.le (by decide : 5 ≠ 0))
      (Real.rpow_lt_rpow hl.le h ht).le (Real.rpow_pos_of_pos hl _) (pow_nonneg v.le _)).ne hh
  have ht : 2-3*p.k < 0 := by linarith
  have hh' : shape r < shape l := by linarith only [H,mul_neg_of_neg_of_pos ht (sub_pos.mpr hd)]
  exact (mul_lt_mul (pow_lt_pow_left₀ hh' v.le (by decide : 5 ≠ 0))
    (Real.rpow_lt_rpow_of_neg hl h ht).le (Real.rpow_pos_of_pos hr _) (pow_nonneg u.le _)).ne hh.symm

/-- The comparison is global on the two positive wings. -/
theorem height_distinct (hp : p.saddleRange) (hm : p.p = p.pStar)
    (hk : p.k ≠ 2/3) {x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (h : height p x = height p y) : unitPart p x ≠ unitPart p y := by
  intro eq
  obtain ⟨l,r,hl,hlA,hAr,he,hd⟩ := paired_rolle (grounded p hp)
    (u_deriv p hp hm) hx hxy (congrArg Neg.neg h) eq
  change -height p l = -height p r at he
  change (phi p l/(1+p.A)*heightD p l)*(-heightD p r) =
    (phi p r/(1+p.A)*heightD p r)*(-heightD p l) at hd
  have a := hp.1
  have h₁ := (heightD_left p hl hlA).ne
  have h₂ := (heightD_right p (a.trans hAr) hAr).ne'
  have hu : phi p l = phi p r := by
    field_simp at hd
    linarith only [hd]
  obtain ⟨s,t,hs,hsA,hAt,he',hd'⟩ := paired_rolle (slopePeak p hp)
    (fun _ h => height_derivative p hp h) hl (hlA.trans hAr) (congrArg Neg.neg hu) (neg_inj.mp he)
  change -phi p s = -phi p t at he'
  change heightD p s * (-(3/(1+p.A)*rate p t*heightD p t)) =
    heightD p t * (-(3/(1+p.A)*rate p s*heightD p s)) at hd'
  have h₃ := (heightD_left p hs hsA).ne
  have h₄ := (heightD_right p (a.trans hAt) hAt).ne'
  apply rate_injective p hm hk hs (hsA.trans hAt) (neg_inj.mp he')
  field_simp at hd'
  linarith only [hd']

/-- No ordinary upper periodic orbit exists. No sign of the
residue, definiteness, or hypothesis on the other nest occurs. -/
theorem no_upper (hp : p.saddleRange) (hk : 0 < p.k) (ht : p.k ≠ 2/3)
    (hm : p.p = p.pStar) (ha : p.α = 0) (hb : p.β ≠ 0) (hw : p.θ = p.β * p.f p.p)
    (L : Loop p.field) (hs : ∃ t, 0 < (L.z t).2) : False := by
  have hq : p.q ≠ -1 := by
    have hi : p.p < 1 := (div_lt_one (by linarith [hp.1])).mpr (by linarith)
    rw [hm,Params.pStar,Params.k] at hi
    linarith
  obtain ⟨d⟩ := arcs_of_positive hp L hs
  obtain ⟨x,y,hx,hxA,hAy,he,hW⟩ := (d.paired hp).matched.1
  have hS : S p x < S p y := Real.rpow_lt_rpow hx.le (hxA.trans hAy) hk
  have hv := force_difference p hp hq hk hx hxA hAy he
  rw [hW,sub_self,ha,zero_mul,add_zero,hw] at hv
  have hh := (mul_eq_zero.mp hv.symm).resolve_left (sub_pos.mpr hS).ne'
  have hi : D p x y = p.f p.p := by
    apply mul_left_cancel₀ hb
    linarith only [hh]
  have hd := (div_eq_iff (sub_pos.mpr hS).ne').mp hi
  apply height_distinct p hp hm ht hx (hxA.trans hAy) he
  unfold unitPart
  linarith only [hd]
end
end Chambers.Bautin.Comparison

