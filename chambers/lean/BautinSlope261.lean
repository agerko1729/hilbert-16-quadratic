import BautinArc261

/-! Adapted from the accompanying manuscript's ChamberBautinSlope
for the four-coordinate measured profile. -/
open Set FourCycles Filter
open BautinMixed (Arc E D)
open BautinArc (area scale Third origin quad)
open scoped Topology
noncomputable section
namespace BautinSlope
variable {a : BautinMixed.Profile} {b q w t x u v : ℝ} {f : ℝ→ℝ}
def on (q : ℝ) := 1/3 < q ∧ q < 1
def good (b : ℝ) := 1/2 < b ∧ b < 1
def X (q : ℝ) := (area q)⁻¹
def S (q : ℝ) := area q*scale q
def Y (q : ℝ) := q/(1+q)
def J (q : ℝ) := 1+2*Y q
def center (b q : ℝ) := b*S q/J q
def N (q b w v : ℝ) := quad b v*X q+(b*(scale q-1)-2*v*(X q-1))*w+(b*S q-J q*v)*w^2
def P (q b w v : ℝ) := (q+(1-b)*v)*X q/(1-q)+(X q-1)*w+Y q*w^2
def R (q b w v : ℝ) := N q b w v/P q b w v

theorem valid (h : Third a) : on a.q := ⟨h.q,a.q_lt⟩
theorem values (h : on q) : 0 < area q ∧ 0 < scale q ∧ 0 < X q ∧ 0 < S q ∧ 0 < Y q ∧ 0 < J q := by
  have hq : 0 < q := by linarith only [h.1]
  have h₀ : 0 < 2-q := by linarith only [h.2]
  have h₁ : 0 < 3*q-1 := by linarith only [h.1]
  unfold X S J Y area scale
  exact ⟨by positivity,by positivity,by positivity,by positivity,by positivity,by positivity⟩

theorem matchJ (a : BautinMixed.Profile) : BautinMixed.J a=J a.q := by
  have := a.q_pos
  unfold BautinMixed.J J Y
  field_simp;ring

theorem matchC (h : Third a) : origin a b=center b a.q := by
  rw [origin,matchJ,h.center,h.root]
  unfold center S
  have ht := a.A_pos
  field_simp

theorem matchN (h : Third a) (hx : 0 < x) :
    N a.q b x⁻¹ v=E a b x v/(a.A*x^2) := by
  have ha := a.A_pos
  unfold N X S E quad
  rw [matchJ,h.center,h.root,←h.damping]
  field_simp;ring

theorem matchP (h : Third a) (hx : 0 < x) :
    P a.q b x⁻¹ v=D a b x v/((1-a.q)*a.A*x^2) := by
  have ha := a.A_pos
  have hk := sub_pos.mpr a.q_lt
  have hq := a.q_pos
  unfold P X Y D
  rw [←h.damping]
  field_simp

theorem profile (hp : Third a) (h : Arc a b f) (hx : 0 < x) :
    f x∈Icc 0 1 ∧ 0 ≤ N a.q b x⁻¹ (f x) ∧ 0 < P a.q b x⁻¹ (f x) ∧
     HasDerivAt f (R a.q b x⁻¹ (f x)/x) x := by
  have he := BautinArc.between hp h
  have ht := he.2.1.le
  have hl := BautinArc.above h hx
  rw [min_eq_left ht] at hl
  have ha := a.A_pos
  have hk := sub_pos.mpr a.q_lt
  have hd := h.positive _ hx
  refine ⟨⟨he.1.le.trans hl,BautinArc.below h hx ht⟩,?_,?_,?_⟩
  · rw [matchN hp hx]
    exact div_nonneg (BautinArc.positive h ht hx) (by positivity)
  · rw [matchP hp hx];positivity
  refine (h.eq x hx).congr_deriv ?_
  rw [R,matchN hp hx,matchP hp hx]
  field_simp
def rises (g : ℝ→ℝ) (q : ℝ) := ∃ r, HasDerivAt g r q ∧ 0 < r
def falls (g : ℝ→ℝ) (q : ℝ) := ∃ r, HasDerivAt g r q ∧ r < 0

theorem trends (hq : on q) :
    falls area q ∧ falls scale q ∧ rises X q ∧ falls S q ∧ rises Y q ∧ rises J q := by
  have hu : 0 < q := by linarith only [hq.1]
  have ht : 0 < 3*q-1 := by linarith only [hq.1]
  have hv := values hq
  let t := hasDerivAt_id' q
  have ha : HasDerivAt area (-10/(1+2*q)^2) q :=
    (((t.const_sub 2).const_mul 2).fun_div ((t.const_mul 2).const_add 1) (by positivity)).congr_deriv (by ring)
  have hb : HasDerivAt scale (-15/(3*q-1)^2) q :=
    (((t.const_sub 2).const_mul 3).fun_div ((t.const_mul 3).sub_const 1) ht.ne').congr_deriv (by ring)
  have hd : HasDerivAt Y (1/(1+q)^2) q :=
    (t.fun_div (t.const_add 1) (by positivity)).congr_deriv (by ring)
  have hl : -10/(1+2*q)^2 < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hr : -15/(3*q-1)^2 < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hh := hv.1
  have he := hv.2.1
  refine ⟨⟨_,ha,hl⟩,⟨_,hb,hr⟩,⟨_,ha.inv hh.ne',?_⟩,⟨_,ha.fun_mul hb,?_⟩,
     ⟨_,hd,by positivity⟩,⟨_,(hd.const_mul 2).const_add 1,by positivity⟩⟩
  · exact div_pos (neg_pos.mpr hl) (by positivity)
  exact add_neg (mul_neg_of_neg_of_pos hl he) (mul_neg_of_pos_of_neg hh hr)
theorem start_falls (h : on q) (hb : good b) : falls (center b) q := by
  obtain ⟨_,_,_,⟨i,hi,ui⟩,_,⟨j,hj,uj⟩⟩ := trends h
  obtain ⟨_,_,_,hs,_,ht⟩ := values h
  have hv : 0 < b := by linarith only [hb.1]
  refine ⟨_,(hi.const_mul b).fun_div hj ht.ne',?_⟩
  exact div_neg_of_neg_of_pos
     (sub_neg.mpr ((mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hv ui) ht).trans
       (mul_pos (mul_pos hv hs) uj))) (sq_pos_of_pos ht)

theorem speed (h : on q) (hb : good b) (hw : 0 < w) (hv : v∈Icc 0 1) :
    falls (fun q => N q b w v) q ∧ rises (fun q => P q b w v) q := by
  obtain ⟨_,⟨u,hu,hU⟩,⟨x,hx,hX⟩,⟨s,hs,hS⟩,⟨y,hy,hY⟩,⟨j,hj,hJ⟩⟩ := trends h
  have hq : 0 < q := by linarith only [h.1]
  have hk := sub_pos.mpr h.2
  have ht : 0 < b := by linarith only [hb.1]
  have h₀ := hv.1
  have h₁ := hb.2
  have ht' : 0 < X q := (values h).2.2.1
  have hi : quad b v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv.2)
    (by linarith only [hb.1,mul_le_mul_of_nonneg_left hv.2 (sub_nonneg.mpr h₁.le)])
  have hl := ((hu.sub_const 1).const_mul b).fun_sub ((hx.sub_const 1).const_mul (2*v))
  have hr := (hs.const_mul b).fun_sub (hj.mul_const v)
  let d := hasDerivAt_id' q
  have hg := ((d.add_const ((1-b)*v)).fun_mul hx).fun_div (d.const_sub 1) hk.ne'
  refine ⟨⟨_,((hx.const_mul (quad b v)).fun_add (hl.mul_const w)).fun_add (hr.mul_const (w^2)),?_⟩,
     ⟨_,(hg.fun_add ((hx.sub_const 1).mul_const w)).fun_add (hy.mul_const (w^2)),?_⟩⟩
  · have hh : b*u-2*v*x < 0 := sub_neg.mpr ((mul_neg_of_pos_of_neg ht hU).trans_le (by positivity))
    have he : b*s-j*v < 0 := sub_neg.mpr ((mul_neg_of_pos_of_neg ht hS).trans_le (by positivity))
    exact add_neg (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonpos_of_nonneg hi hX.le)
       (mul_neg_of_neg_of_pos hh hw)) (mul_neg_of_neg_of_pos he (sq_pos_of_pos hw))
  simp only [one_mul,mul_neg,mul_one,sub_neg_eq_add]
  positivity

theorem parameter (h : on q) (hb : good b) (hw : 0 < w) (hv : v∈Icc 0 1)
    (hn : 0 ≤ N q b w v) (hd : 0 < P q b w v) :
    falls (fun x => R x b w v) q := by
  obtain ⟨⟨u,hu,hu'⟩,⟨t,ht,ht'⟩⟩ := speed h hb hw hv
  exact ⟨_,hu.fun_div ht hd.ne',div_neg_of_neg_of_pos
     (sub_neg.mpr ((mul_neg_of_neg_of_pos hu' hd).trans_le (mul_nonneg hn ht'.le)))
     (sq_pos_of_pos hd)⟩

def DN (q b w u v : ℝ) := (1-(1-b)*(u+v))*X q-2*(X q-1)*w-J q*w^2
def DP (q b : ℝ) := (1-b)*X q/(1-q)
def secant (q b w u v : ℝ) :=
  (DN q b w u v*P q b w v-N q b w v*DP q b)/(P q b w u*P q b w v)

theorem equality (hu : 0 < P q b w u) (hv : 0 < P q b w v) :
    R q b w u-R q b w v=secant q b w u v*(u-v) := by
  unfold R secant
  field_simp
  unfold DN DP P N quad
  ring

theorem variable_slope (hv : 0 < P q b w v) :
    HasDerivAt (R q b w) (secant q b w v v) v := by
  let d := hasDerivAt_id' v
  have h₁ := ((d.sub_const 1).fun_mul ((d.const_mul (1-b)).const_sub b)).mul_const (X q)
  have h₂ := (((d.const_mul 2).mul_const (X q-1)).const_sub (b*(scale q-1))).mul_const w
  have h₃ := ((d.const_mul (J q)).const_sub (b*S q)).mul_const (w^2)
  have hn : HasDerivAt (N q b w) (DN q b w v v) v :=
    ((h₁.fun_add h₂).fun_add h₃).congr_deriv (by unfold DN;ring)
  have hd : HasDerivAt (P q b w) (DP q b) v :=
    ((((((d.const_mul (1-b)).const_add q).mul_const (X q)).div_const (1-q)).add_const
       ((X q-1)*w)).add_const (Y q*w^2)).congr_deriv (by unfold DP;ring)
  exact (hn.fun_div hd hv.ne').congr_deriv (by unfold secant;rw [pow_two])

theorem horizon (h : on q) (hb : good b) :
    0 < P q b 0 1 ∧ 0 < secant q b 0 1 1 := by
  have hk := sub_pos.mpr h.2
  have hp := sub_pos.mpr hb.2
  have hq : 0 < q := by linarith only [h.1]
  have hx := (values h).2.2.1
  have hz : 0 < P q b 0 1 := by unfold P;simp;positivity
  have he : N q b 0 1=0 := by simp [N,quad]
  have hd : 0 < DN q b 0 1 1 := by
    have hu : 0 < 2*b-1 := by linarith only [hb.1]
    unfold DN;linarith only [mul_pos hu hx]
  refine ⟨hz,?_⟩
  unfold secant
  rw [he,zero_mul,sub_zero]
  positivity

theorem eventual (h : on q) (hb : good b) {g : ℝ→ℝ}
    (hf : Tendsto f atTop (𝓝 1)) (hg : Tendsto g atTop (𝓝 1)) :
    ∀ᶠ x : ℝ in atTop, 0 < P q b x⁻¹ (g x) ∧ 0 < secant q b x⁻¹ (f x) (g x) := by
  let a : ℝ × ℝ × ℝ := (0,1,1)
  have ht : Tendsto (fun t => (t⁻¹,f t,g t)) atTop (𝓝 a) :=
    tendsto_inv_atTop_zero.prodMk_nhds (hf.prodMk_nhds hg)
  have hp := horizon h hb
  have h₀ : ContinuousAt (fun x : ℝ×ℝ×ℝ => P q b x.1 x.2.2) a := by
    unfold P;fun_prop
  have h₁ : ContinuousAt (fun x : ℝ×ℝ×ℝ => P q b x.1 x.2.1) a := by
    unfold P;fun_prop
  have hv : ContinuousAt (fun x : ℝ×ℝ×ℝ => secant q b x.1 x.2.1 x.2.2) a := by
    unfold secant
    refine ContinuousAt.div ?_ (h₁.mul h₀) (mul_ne_zero hp.1.ne' hp.1.ne')
    unfold DN N quad;fun_prop
  exact ((h₀.tendsto.comp ht).eventually_const_lt hp.1).and
     ((hv.tendsto.comp ht).eventually_const_lt hp.2)

theorem increase (h : on q) (ht : on t) (hu : q < t)
    (h' : ∀ x, on x → rises f x) : f q < f t := by
  have hyp (x : ℝ) (hx : x ∈Icc q t) := h' x ⟨h.1.trans_le hx.1,hx.2.trans_lt ht.2⟩
  apply Excursion.rises hu
  · intro x hx
    obtain ⟨_,hh,_⟩ := hyp _ hx
    exact hh.continuousAt.continuousWithinAt
  intro x hx
  obtain ⟨_,hh,hp⟩ := hyp _ (Ioo_subset_Icc_self hx)
  rwa [hh.deriv]

theorem decrease (h : on q) (ht : on t) (hu : q < t)
    (h' : ∀ x, on x → falls f x) : f t < f q := by
  apply neg_lt_neg_iff.mp
  apply increase (f:= -f) h ht hu
  intro x hx
  obtain ⟨_,hd,he⟩ := h' _ hx
  exact ⟨_,hd.neg,neg_pos.mpr he⟩

theorem compare (h : on q) (ht : on t) (hu : q < t) (hb : good b) (hw : 0 < w) (hv : v∈Icc 0 1)
    (hn : 0 ≤ N t b w v) (hh : 0 < P q b w v) : R t b w v < R q b w v := by
  have hl := decrease h ht hu (fun _ he => (speed he hb hw hv).1)
  have hr := increase h ht hu (fun _ he => (speed he hb hw hv).2)
  exact (div_le_div_of_nonneg_left hn hh hr.le).trans_lt (div_lt_div_of_pos_right hl hh)

end BautinSlope
