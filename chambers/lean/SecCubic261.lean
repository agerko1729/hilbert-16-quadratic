import SecRoot261

/-! Angular regularity on the nonpositive saddle-parameter
interval of a simple weak attractor. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecWeak
variable {a b h d c : ℝ}

def cubic (a b h d z : ℝ) := z^3-d*z^2+(1+b-a)*z+h-d

theorem factor (a b h d : ℝ) : ∃ r x u, d=x+r ∧
    delta (S a b h d)=(x^2-4*u)*(r^2-x*r+u)^2 ∧
    ∀ z, cubic a b h d z=(z-r)*(z^2-x*z+u) := by
  obtain ⟨r,hr⟩ := Binary.real_root (a:=1) (b:= -d) (c:=1+b-a) (d:=h-d) one_ne_zero
  let x := d-r
  let u := 1+b-a-x*r
  have h₁ : d=x+r := by unfold x;ring
  have h₂ : a=A x u r b := by unfold A u;ring
  have h₃ : h=H x u r := by
    unfold H u x
    unfold Binary.cubic at hr
    linear_combination hr
  refine ⟨r,x,u,h₁,?_,fun z => ?_⟩
  · rw [h₁,h₂,h₃];exact discriminant x u r b
  rw [h₁,h₂,h₃];unfold cubic A H;ring

theorem negative_wing (hn : delta (S a b h d)<0) (hh : h<d) :
    ∀ z ≤ (0:ℝ), cubic a b h d z<0 := by
  obtain ⟨r,x,u,hd,he,hc⟩ := factor a b h d
  rw [he] at hn
  have ha := neg_of_mul_neg_left hn (sq_nonneg _)
  have hh' (z : ℝ) : 0<z^2-x*z+u := by nlinarith only [ha,sq_nonneg (2*z-x)]
  have hr : 0<r := by
    have hv : cubic a b h d 0<0 := by simpa [cubic] using hh
    rw [hc] at hv
    exact sub_neg.mp (neg_of_mul_neg_left hv (hh' 0).le)
  intro z hz;rw [hc]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr (hz.trans_lt hr)) (hh' z)

theorem delta_wing (hd : d≤0) (hh : ∀ z ≤ (0:ℝ), cubic a b h d z<0) : delta (S a b h d)<0 := by
  obtain ⟨r,x,u,ht,he,hc⟩ := factor a b h d
  have hr : 0<r := by
    by_contra! hn
    have h₁ := hh r hn
    rw [hc,sub_self,zero_mul] at h₁
    exact lt_irrefl _ h₁
  have hx : x<0 := by linarith only [hr,ht,hd]
  have hu : x^2-4*u<0 := by
    by_contra! hn
    let z := (x-Real.sqrt (x^2-4*u))/2
    have hz : z≤0 := by unfold z;linarith only [hx,Real.sqrt_nonneg (x^2-4*u)]
    have hh := hh z hz
    have he : z^2-x*z+u=0 := by unfold z;nlinarith only [Real.sq_sqrt hn]
    rw [hc,he,mul_zero] at hh
    exact lt_irrefl _ hh
  rw [he]
  exact mul_neg_of_neg_of_pos hu (sq_pos_of_pos (by nlinarith only [hu,sq_nonneg (2*r-x)]))

theorem delta_derivative (hd : d^2<3*(1+b-a)) : delta (S a b h d)<0 := by
  have he : 27*delta (S a b h d)=4*(d^2-3*(1+b-a))^3-
      (27*(h-d)+9*d*(1+b-a)-2*d^3)^2 := by simp [delta,S,Binary.delta];ring
  have hn : (d^2-3*(1+b-a))^3<0 := (by decide : Odd 3).pow_neg (sub_neg.mpr hd)
  linarith only [he,hn,sq_nonneg (27*(h-d)+9*d*(1+b-a)-2*d^3)]

theorem Gap.small (hg : Gap a b h) : |h|<a+3*b := by
  have hb := hg.bpos
  have ha := hg.1
  apply abs_lt.mpr
  constructor <;> nlinarith only [ha,hb,hg.2,sq_nonneg (a+b),sq_nonneg b]

theorem Gap.advance (hg : Gap a b h) (hn : delta (S a b h d)<0) (he : 0<ell a b h d)
    (hc : c ∈ Icc d 0) : delta (S a b h c)<0 := by
  have hv : 0<a+3*b := by linarith only [hg.1,hg.bpos]
  have hd := hc.1.trans hc.2
  unfold ell at he
  rcases lt_or_ge (a+2*b) 1 with hm|hm
  · have h₁ : a+2*b-1<d := by
      apply lt_of_mul_lt_mul_left _ hv.le
      linarith only [he,mul_lt_mul_of_neg_left ((le_abs_self h).trans_lt hg.small) (sub_neg.mpr hm)]
    apply delta_derivative
    have h₂ : -1<c := by linarith only [hg.1,hg.bpos,h₁,hc.1]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (show 0≤1+c by linarith only [h₂]) hc.2,hg.bpos,hm,h₁,hc.1]
  have hh : h<d := by
    by_contra! hh
    linarith only [he,mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hm),
      mul_nonpos_of_nonneg_of_nonpos (add_nonneg zero_le_one hg.bpos.le) hd]
  apply delta_wing hc.2
  intro z hz
  have hv := negative_wing hn hh z hz
  unfold cubic at hv ⊢
  linarith only [hv,hc.1,mul_le_mul_of_nonneg_right hc.1 (sq_nonneg z)]

end Chambers.SecWeak
