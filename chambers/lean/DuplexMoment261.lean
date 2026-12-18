import DualChart261

/-! Primitive of a singular but integrable projective density.
The fourth divided difference is positive up to the equator,
by the Cauchy mean value theorem. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Dual.Moment
variable {n t : ℝ}

def stem (n : ℝ) (j : ℕ) (t : ℝ) := t^(n+(j:ℝ)+1) / (n+j+1)
theorem cont (h : -1<n) (j : ℕ) : Continuous (stem n j) :=
  (Real.continuous_rpow_const (by linarith only [h,show (0:ℝ)≤j by positivity])).div_const _

theorem stem_rate (h : -1<n) (j : ℕ) (ht : 0<t) :
    HasDerivAt (stem n j) (t^n*t^j) t := by
  have hp : 0<n+(j:ℝ)+1 := by linarith only [h,show (0:ℝ)≤j by positivity]
  apply ((Real.hasDerivAt_rpow_const (p:=n+j+1) (.inl ht.ne')).div_const _).congr_deriv
  rw [add_sub_cancel_right,Real.rpow_add ht,Real.rpow_natCast,mul_div_cancel_left₀ _ hp.ne']

def P (n t : ℝ) := stem n 3 t - 3*stem n 2 t + 3*stem n 1 t - stem n 0 t
theorem steady (h : -1<n) : Continuous (P n) :=
  (((cont h 3).sub (continuous_const.mul (cont h 2))).add (continuous_const.mul (cont h 1))).sub (cont h 0)
def Q (t : ℝ) := (t-1)^4
def K (n t : ℝ) := if t=1 then 1/4 else (P n t-P n 1)/Q t
def E (n t : ℝ) := (t-1)*K n t

theorem rate (h : -1<n) (ht : 0<t) : HasDerivAt (P n) ((t-1)^3*t^n) t := by
  let r (i : ℕ) := stem_rate h i ht
  apply ((((r 3).sub ((r 2).const_mul 3)).add ((r 1).const_mul 3)).sub (r 0)).congr_deriv
  ring

theorem qr (t : ℝ) : HasDerivAt Q (4*(t-1)^3) t := by
  apply (((hasDerivAt_id t).sub_const 1).pow 4).congr_deriv
  simp

theorem sample (h : -1<n) (ht : 0≤t) :
    ∃ y, 0<y ∧ |y-1|≤|t-1| ∧ K n t=y^n/4 := by
  by_cases e : t=1
  · exact ⟨1,zero_lt_one,by simp,by simp [K,e]⟩
  have hs (a b : ℝ) (ha : 0≤a) (hab : a<b) :=
    exists_ratio_hasDerivAt_eq_ratio_slope (P n) (fun y => (y-1)^3*y^n) hab
      (steady h).continuousOn (fun y hy => rate h (ha.trans_lt hy.1))
      Q (fun y => 4*(y-1)^3) (show Continuous Q by unfold Q;fun_prop).continuousOn (fun y _ => qr y)
  have he : ∃ y, 0<y ∧ |y-1|≤|t-1| ∧ y≠1 ∧ Q t*((y-1)^3*y^n)=(P n t-P n 1)*(4*(y-1)^3) := by
    rcases lt_or_gt_of_ne e with hl|hl
    · obtain ⟨y,hy,hh⟩ := hs t 1 ht hl
      refine ⟨y,ht.trans_lt hy.1,?_,hy.2.ne,?_⟩
      · rw [abs_of_neg (sub_neg.mpr hy.2),abs_of_neg (sub_neg.mpr hl)]
        linarith only [hy.1]
      rw [show Q 1=0 by simp [Q]] at hh
      linear_combination -hh
    obtain ⟨y,hy,hh⟩ := hs 1 t zero_le_one hl
    refine ⟨y,zero_lt_one.trans hy.1,?_,hy.1.ne',?_⟩
    · rw [abs_of_pos (sub_pos.mpr hy.1),abs_of_pos (sub_pos.mpr hl)]
      linarith only [hy.2]
    rwa [show Q 1=0 by simp [Q],sub_zero] at hh
  obtain ⟨y,hp,hb,hy,hh⟩ := he
  refine ⟨y,hp,hb,?_⟩
  rw [K,ite_eq_right e,div_eq_div_iff (show Q t≠0 from pow_ne_zero _ (sub_ne_zero.mpr e)) (by norm_num)]
  exact mul_right_cancel₀ (pow_ne_zero 3 (sub_ne_zero.mpr hy)) (by linear_combination -hh)

theorem positive (h : -1<n) (ht : 0≤t) : 0<K n t := by
  obtain ⟨y,hy,_,hk⟩ := sample h ht
  rw [hk];positivity

theorem away (e : t≠1) : K n =ᶠ[𝓝 t] fun x => (P n x-P n 1)/Q x := by
  filter_upwards [eventually_ne_nhds e] with _ hx
  simp only [K,ite_eq_right hx]

theorem full (h : -1<n) : Continuous (K n) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases e : t=1
  · subst t
    have hc : ContinuousAt (fun t : ℝ => t^n/4) 1 :=
      (Real.hasDerivAt_rpow_const (.inl one_ne_zero)).continuousAt.div_const _
    rw [Metric.continuousAt_iff] at hc ⊢
    intro ε hε
    obtain ⟨δ,hδ,hf⟩ := hc ε hε
    refine ⟨min δ 1,lt_min hδ zero_lt_one,fun t ht => ?_⟩
    rw [Real.dist_eq] at ht
    obtain ⟨y,_,hb,he⟩ := sample h (t:=t) (by linarith only [(abs_lt.mp (lt_min_iff.mp ht).2).1])
    rw [he,show K n 1=(1:ℝ)^n/4 by simp [K]]
    apply hf
    rw [Real.dist_eq]
    exact hb.trans_lt (lt_min_iff.mp ht).1
  have hq : Continuous Q := by unfold Q;fun_prop
  exact (((steady h).sub continuous_const).continuousAt.div hq.continuousAt
    (pow_ne_zero _ (sub_ne_zero.mpr e))).congr_of_eventuallyEq (away e)

theorem extended (h : -1<n) : Continuous (E n) := (continuous_id.sub continuous_const).mul (full h)

theorem driven (h : -1<n) (ht : 0<t) : HasDerivAt (E n) (t^n-3*K n t) t := by
  by_cases e : t=1
  · subst t
    rw [show (1:ℝ)^n-3*K n 1=K n 1 by norm_num [K]]
    apply hasDerivAt_iff_tendsto_slope.mpr
    apply ((full h).tendsto 1 |>.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    change x≠1 at hx
    rw [slope_def_field,E,E,sub_self,zero_mul,sub_zero,mul_div_cancel_left₀ _ (sub_ne_zero.mpr hx)]
  have hq : Q t≠0 := pow_ne_zero _ (sub_ne_zero.mpr e)
  have he := ((rate h ht).sub_const (P n 1)).div (qr t) hq
  have hn := he.congr_of_eventuallyEq (away e)
  apply (((hasDerivAt_id t).sub_const 1).fun_mul hn).congr_deriv
  simp only [id_eq,K,ite_eq_right e,Q]
  field_simp
  ring
end Chambers.Dual.Moment
