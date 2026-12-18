import SecGauge261

/-! Continuous angular factor up to its first repeated
direction. Cardano's real formula makes the closure of
the region with one direction explicit. -/
open Set
noncomputable section
namespace Chambers.SecPair.Cardano
def pos (x : ℝ) := (max x 0) ^ ((3:ℝ)⁻¹)
def root (x : ℝ) := pos x-pos (-x)
theorem cube (x : ℝ) : root x^3=x := by
  have h (y : ℝ) (hy : 0≤y) : root y^3=y := by
    unfold root pos
    rw [max_eq_left hy,max_eq_right (neg_nonpos.mpr hy),Real.zero_rpow (by norm_num),sub_zero]
    exact Real.rpow_inv_natCast_pow hy (by norm_num : (3:ℕ)≠0)
  rcases le_total 0 x with hx|hx
  · exact h x hx
  have hp := h (-x) (neg_nonneg.mpr hx)
  rw [show root (-x)= -root x by simp [root]] at hp
  linear_combination -hp

@[fun_prop]
theorem root_cont : Continuous root := by
  have h : Continuous pos := (Real.continuous_rpow_const (by norm_num : (0:ℝ)≤3⁻¹)).comp
    (continuous_id.max continuous_const)
  exact h.sub (h.comp continuous_neg)

variable (a b c : ℝ)
def p := a^2/9-b/3
def q := a^3/27-a*b/6-c/2
def D := (q a b c)^2-(p a b)^3
def g := root (q a b c+Real.sqrt (D a b c))
def h := root (q a b c-Real.sqrt (D a b c))
def r := g a b c+h a b c+a/3
def x := a-r a b c
def u := b-x a b c*r a b c

theorem delta_eq : Binary.delta 1 (-a) b c= -108*D a b c := by unfold Binary.delta D p q;ring

variable {a b c}
theorem pair (hd : 0≤D a b c) : g a b c*h a b c=p a b := by
  have he : (g a b c*h a b c)^3=(p a b)^3 := by
    rw [mul_pow,g,h,cube,cube,show ∀ q t : ℝ,(q+t)*(q-t)=q^2-t^2 by intros;ring,Real.sq_sqrt hd]
    unfold D;ring
  exact (show Odd 3 by decide).pow_injective he

theorem last (hd : 0≤D a b c) : c= -r a b c*u a b c := by
  have hp := pair hd
  have hm : (g a b c)^3+(h a b c)^3=2*q a b c := by rw [g,h,cube,cube];ring
  unfold p at hp
  unfold q at hm
  unfold u x r
  linear_combination hm+3*(g a b c+h a b c)*hp

theorem width (hd : 0≤D a b c) : 4*u a b c-(x a b c)^2=3*(g a b c-h a b c)^2 := by
  have hp := pair hd
  unfold p at hp
  unfold u x r
  linear_combination 12*hp

theorem strict (hd : 0<D a b c) : (x a b c)^2<4*u a b c := by
  have hn : g a b c≠h a b c := by
    intro he
    have hv := congrArg (fun t : ℝ => t^3) he
    rw [g,h,cube,cube] at hv
    linarith only [hv,Real.sqrt_pos.mpr hd]
  rw [←sub_pos,width hd.le]
  exact mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))

theorem merged (hd : D a b c=0) : (x a b c)^2=4*u a b c := by
  have he := width hd.ge
  have hv : g a b c=h a b c := by simp [g,h,hd]
  rw [hv] at he
  linarith only [he]

end Chambers.SecPair.Cardano
