import BautinMixed261

/-! Adapted from the accompanying manuscript's ChamberBautinArc
for the four-coordinate measured profile. -/
open Set FourCycles Filter
open BautinMixed (Arc E D J)
open scoped Topology
noncomputable section
namespace BautinArc
variable {a : BautinMixed.Profile} {b u v x y t z r : ℝ} {f : ℝ→ℝ}
def origin (a : BautinMixed.Profile) (b : ℝ) := b*a.ρ*a.S/(a.A*J a)
def quad (b r : ℝ) := (r-1)*(b-(1-b)*r)
def linear (a : BautinMixed.Profile) (b r : ℝ) := b*(a.S-a.ρ)-2*(1-a.A)*r
def curve (A B C x : ℝ) := A*x^2+B*x+C

theorem interpolate {A B C : ℝ} (ha : A < 0) (hx : x < y) (hy : y < z)
    (hl : 0 ≤ curve A B C x) (hr : 0 ≤ curve A B C z) : 0 < curve A B C y := by
  have he : (z-x)*curve A B C y =
      (z-y)*curve A B C x+(y-x)*curve A B C z+(-A)*(y-x)*(z-y)*(z-x) := by
    unfold curve;ring
  have hu := sub_pos.mpr hx
  have hv := sub_pos.mpr hy
  have hw := sub_pos.mpr (hx.trans hy)
  have hb := neg_pos.mpr ha
  exact (mul_pos_iff_of_pos_left hw).mp (he.symm ▸ (by positivity))

theorem weight (a : BautinMixed.Profile) : 0 < a.A * J a := by
  have := a.A_pos
  have := a.q_pos
  unfold J;positivity

theorem polynomial (a : BautinMixed.Profile) (b r x : ℝ) :
    E a b x r=curve (quad b r) (linear a b r) (a.A*J a*(origin a b-r)) x := by
  unfold E curve quad linear origin
  rw [mul_sub (a.A*J a),mul_div_cancel₀ _ (weight a).ne']
  ring

theorem concave (hh : 1/2 < b) (he : b < 1) (hr : r < 1) (hx : x < y) (hy : y < z)
    (h₀ : 0 ≤ E a b x r) (h₁ : 0 ≤ E a b z r) : 0 < E a b y r := by
  have hp : quad b r < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hr)
    (by linarith only [hh,mul_lt_mul_of_pos_left hr (sub_pos.mpr he)])
  simp only [polynomial] at h₀ h₁ ⊢
  exact interpolate hp hx hy h₀ h₁

theorem convex (hr : 0 < quad b r) (hx : x < y) (hy : y < z)
    (h₀ : E a b x r ≤ 0) (h₁ : E a b z r ≤ 0) : E a b y r < 0 := by
  have h (u : ℝ) : -E a b u r=curve (-quad b r) (-linear a b r) (- (a.A*J a*(origin a b-r))) u := by
    rw [polynomial];unfold curve;ring
  rw [←neg_nonneg,h] at h₀ h₁
  rw [←neg_pos,h]
  exact interpolate (neg_neg_of_pos hr) hx hy h₀ h₁

section
variable (h : Arc a b f)
include h
theorem down (hx : 0 < x) (hy : x < y) (hl : r < f x) (hr : f y < r) :
    ∃ t∈Ioo x y, E a b t r≤0 := by
  by_contra! bad
  have hv (t : ℝ) (ht : t∈Icc x y) := (h.eq _ (hx.trans_le ht.1)).sub_const r
  have hz : 0 < f y-r := by
    apply Excursion.upcross hy (fun _ ht => (hv _ ht).differentiableAt) _ (sub_pos.mpr hl).le
    intro t ht he
    have ha := hx.trans_le ht.1
    have he' := sub_eq_zero.mp he
    have hh : t∈Ioo x y := ⟨ht.1.lt_of_ne (by rintro rfl;exact hl.ne' he'),
      ht.2.lt_of_ne (by rintro rfl;exact hr.ne he')⟩
    rw [(hv _ ht).deriv]
    exact div_pos (mul_pos (sub_pos.mpr a.q_lt) (he' ▸ bad _ hh)) (mul_pos ha (h.positive _ ha))
  linarith only [hr,hz]

theorem up (hx : 0 < x) (hy : x < y) (hl : f x < r) (hr : r < f y) :
    ∃ t∈Ioo x y, 0≤E a b t r := by
  by_contra! bad
  have hv (t : ℝ) (ht : t∈Icc x y) := (h.eq _ (hx.trans_le ht.1)).const_sub r
  have hz : 0 < r-f y := by
    apply Excursion.upcross hy (fun _ ht => (hv _ ht).differentiableAt) _ (sub_pos.mpr hl).le
    intro t ht he
    have ha := hx.trans_le ht.1
    have he' := (sub_eq_zero.mp he).symm
    have hh : t∈Ioo x y := ⟨ht.1.lt_of_ne (by rintro rfl;exact hl.ne he'),
      ht.2.lt_of_ne (by rintro rfl;exact hr.ne' he')⟩
    rw [(hv _ ht).deriv]
    exact neg_pos.mpr (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr a.q_lt)
        (he' ▸ bad _ hh)) (mul_pos ha (h.positive _ ha)))
  linarith only [hr,hz]

theorem early (hx : 0 < x) (hr : origin a b < r) : ∃ t∈Ioo 0 x, f t < r := by
  have hk : ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 x := Ioo_mem_nhdsGT hx
  exact (hk.and
     (h.left.eventually_lt_const hr)).exists

theorem late (x : ℝ) (hr : r < 1) : ∃ t, x < t ∧ r < f t :=
   ((eventually_gt_atTop x).and (h.right.eventually_const_lt hr)).exists

theorem above (hx : 0 < x) : min (origin a b) 1 ≤ f x := by
  by_contra! bad
  obtain ⟨r,hr,hv⟩ := exists_between bad
  have ⟨hu,hw⟩ := lt_min_iff.mp hv
  have hk : ∀ᶠ z in 𝓝[>] (0:ℝ),z∈Ioo 0 x := Ioo_mem_nhdsGT hx
  obtain ⟨t,ht,hh⟩ := (hk.and
     (h.left.eventually_const_lt hu)).exists
  obtain ⟨y,hy,hq⟩ := late h x hw
  obtain ⟨l,hl,he⟩ := down h ht.1 ht.2 hh hr
  obtain ⟨n,hn,hf⟩ := up h hx hy hr hq
  have h₀ : 0≤E a b 0 r := by
    rw [polynomial]
    unfold curve
    linarith only [mul_pos (weight a) (sub_pos.mpr hu)]
  exact he.not_gt (concave h.bot h.top hw (ht.1.trans hl.1) (hl.2.trans hn.1) h₀ hf)
end
section
variable (h : Arc a b f)
include h
theorem below (hx : 0 < x) (hr : origin a b≤1) : f x ≤ 1 := by
  by_contra! bad
  have ho : 1 < b/(1-b) := (one_lt_div (sub_pos.mpr h.top)).mpr (by linarith only [h.bot])
  obtain ⟨r,hr',hx'⟩ := exists_between (lt_min bad ho)
  have ⟨ht,hu⟩ := lt_min_iff.mp hx'
  have hh : 0 < quad b r := mul_pos (sub_pos.mpr hr')
    (by linarith only [(lt_div_iff₀ (sub_pos.mpr h.top)).mp hu])
  obtain ⟨w,hw,he⟩ := early h hx (hr.trans_lt hr')
  obtain ⟨y,hy,hy'⟩ := ((eventually_gt_atTop x).and (h.right.eventually_lt_const hr')).exists
  obtain ⟨l,hl,ha⟩ := up h hw.1 hw.2 he ht
  obtain ⟨n,hn,hb⟩ := down h hx hy ht hy'
  have h₀ : E a b 0 r≤0 := by
    rw [polynomial]
    unfold curve
    linarith only [mul_neg_of_pos_of_neg (weight a) (sub_neg.mpr (hr.trans_lt hr'))]
  exact ha.not_gt (convex hh (hw.1.trans hl.1) (hl.2.trans hn.1) h₀ hb)
theorem increasing (h₀ : origin a b≤1) : MonotoneOn f (Ioi 0) := by
  intro x hx y hy hxy
  by_contra! bad
  have hh := hxy.lt_of_ne (fun he => bad.ne (congrArg f he.symm))
  obtain ⟨r,hl,hr⟩ := exists_between bad
  have hz := hr.trans_le (below h hx h₀)
  have hw := above h hy
  rw [min_eq_left h₀] at hw
  obtain ⟨u,hu,hu'⟩ := early h hx (hw.trans_lt hl)
  obtain ⟨v,hv,hv'⟩ := late h y hz
  obtain ⟨l,h₁,hL⟩ := up h hu.1 hu.2 hu' hr
  obtain ⟨s,h₂,hS⟩ := down h hx hh hr hl
  obtain ⟨t,h₃,hT⟩ := up h hy hv hl hv'
  exact hS.not_gt (concave h.bot h.top hz (h₁.2.trans h₂.1) (h₂.2.trans h₃.1) hL hT)
theorem positive (h₀ : origin a b≤1) (hx : 0<x) : 0 ≤ E a b x (f x) := by
  have ht := (increasing h h₀).derivWithin_nonneg (x:=x)
  rw [derivWithin_of_mem_nhds (Ioi_mem_nhds hx),(h.eq _ hx).deriv] at ht
  rw [le_div_iff₀ (mul_pos hx (h.positive _ hx)),zero_mul,
      mul_nonneg_iff_of_pos_left (sub_pos.mpr a.q_lt)] at ht
  exact ht
end
section
variable (h : Arc a b f)
include h
theorem edge (he : 1 ≤ origin a b → 0 < linear a b 1) : origin a b < 1 := by
  by_contra! bad
  have ht := he bad
  have hh : origin a b ≤ 1 := by
    rcases h.wall.2.2 with hl|hl
    · exact (div_le_one (weight a)).mpr (by simpa only [J,mul_comm a.A] using hl)
    unfold linear at ht
    linarith only [ht,hl]
  have hr : origin a b=1 := le_antisymm hh bad
  have hc (x : ℝ) (hx : 0 < x) : f x=1 :=
    le_antisymm (below h hx hh) (by simpa only [hr,min_self] using above h hx)
  have hf : f =ᶠ[𝓝 (1:ℝ)] (fun _ : ℝ => 1) :=
    (eventually_gt_nhds (show (0:ℝ) < 1 by norm_num)).mono fun _ hx => hc _ hx
  have hb := h.positive 1 zero_lt_one
  have hd := (h.eq 1 zero_lt_one).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq hf)
  have hz : 0 < E a b 1 (f 1) := by
    rw [hc _ zero_lt_one,polynomial,hr]
    simpa only [curve,quad,sub_self,zero_mul,mul_zero,zero_add,add_zero,mul_one] using ht
  exact (div_pos (mul_pos (sub_pos.mpr a.q_lt) hz) (by positivity)).ne' hd

theorem slope_start (he : origin a b < 1) : 0 < linear a b 1 := by
  by_contra! bad
  have hb : 0 < 2*b-1 := by linarith only [h.bot]
  obtain ⟨x,hx,hf⟩ := late h (2/(2*b-1)) he
  have hh : 0 < x := lt_trans (by positivity) hx
  have hr := below h hh he.le
  have hl : quad b (f x) ≤ (f x-1)*(2*b-1) :=
    mul_le_mul_of_nonpos_left (by linarith only [mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr h.top.le)])
      (sub_nonpos.mpr hr)
  have ht : linear a b (f x) ≤ 2*(1-f x) := by
    unfold linear at bad ⊢
    linarith only [bad,mul_nonneg a.A_pos.le (sub_nonneg.mpr hr)]
  have hd := positive h he.le hh
  rw [polynomial,curve] at hd
  have ha := (div_lt_iff₀ hb).mp hx
  linarith only [hd,mul_neg_of_pos_of_neg (weight a) (sub_neg.mpr hf),
    mul_le_mul_of_nonneg_right hl (sq_nonneg x),mul_le_mul_of_nonneg_right ht hh.le,
    mul_le_mul_of_nonneg_left ha.le (mul_nonneg hh.le (sub_nonneg.mpr hr))]
end

def area (q : ℝ) := 2*(2-q)/(1+2*q)
def scale (q : ℝ) := 3*(2-q)/(3*q-1)

structure Third (a : BautinMixed.Profile) : Prop where
  q : 1/3 < a.q
  damping : a.A=area a.q
  center : a.ρ=a.A
  root : a.S=area a.q * scale a.q

theorem high (hp : Third a) (ht : b < 1) (he : 1 ≤ origin a b) :
    0 < linear a b 1 := by
  have hq := a.q_pos
  have hv := (one_le_div (weight a)).mp he
  rw [hp.center] at hv
  have h₁ : J a ≤ b*a.S := le_of_mul_le_mul_left (by linarith only [hv]) a.A_pos
  have ha : 2 < J a+a.A := by
    rw [hp.damping]
    unfold J area
    field_simp
    linarith only [hq]
  unfold linear
  rw [hp.center]
  linarith only [ha,h₁,mul_lt_mul_of_pos_right ht a.A_pos]

theorem between (hp : Third a) (h : Arc a b f) :
    0 < origin a b ∧ origin a b < 1 ∧ 0 < linear a b 1 ∧ MonotoneOn f (Ioi 0) := by
  have he := edge h (high hp h.top)
  exact ⟨div_pos (mul_pos (mul_pos (by linarith only [h.bot]) a.ρ_pos) a.S_pos)
       (weight a),he,slope_start h he,increasing h he.le⟩

theorem window (hp : Third a) (h : Arc a b f) :
    7/10 < a.q ∧ a.q < 19/20 := by
  obtain ⟨_,h₀,h₁,_⟩ := between hp h
  have hq := a.q_pos
  have hk := a.q_lt
  have he : 0 < 3*a.q-1 := by linarith only [hp.q]
  have hz : a.A < a.S := by
    have ht : 1 < scale a.q := (one_lt_div he).mpr (by linarith only [hk])
    rw [hp.root,←hp.damping]
    exact lt_mul_of_one_lt_right a.A_pos ht
  have ht := (div_lt_one (weight a)).mp h₀
  rw [hp.center] at ht
  have h₂ : b*a.S < J a := lt_of_mul_lt_mul_left (by linarith only [ht]) a.A_pos.le
  have hh := (mul_lt_mul_of_pos_right h.bot a.S_pos).trans h₂
  have hu : 2< a.S+a.A := by
    unfold linear at h₁
    rw [hp.center] at h₁
    linarith only [h₁,mul_lt_mul_of_pos_right h.top (sub_pos.mpr hz)]
  rw [hp.root] at hh hu
  rw [hp.damping] at hu
  unfold scale area J at hh
  unfold scale area at hu
  have hj : 0<a.q*3-1 := by linarith only [he]
  field_simp at hh hu
  constructor
  · by_contra! hv
    have hd : 0 < 15*(a.q^2+7*a.q/10+49/100)+18*(a.q+7/10)-2 := by
      linarith only [hq,sq_nonneg a.q]
    linarith only [hh,mul_nonneg (sub_nonneg.mpr hv) hd.le]
  by_contra! hv
  linarith only [hu,hv,sq_nonneg (a.q-19/20)]

end BautinArc
