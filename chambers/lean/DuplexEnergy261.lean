import OneNarrow261
import Duplex261

/-! A two-point identity replaces the four-root comparison. In a
rectangular chart with both damping roots positive, two distinct
positive-index equilibria cannot both have negative trace. -/
open Set
noncomputable section
namespace Chambers.Tests.Secant
open Chambers.Affine
open Offset (Raw)
variable {p : Raw} {m n : Plane} {l x y : ℝ}

def form (p : Raw) (l : ℝ) := (p.q-1)*l^2+p.B*l+p.C

theorem definite (ha : p.B^2+4*(1-p.q)*p.C < 0) (l : ℝ) :
    0<(p.q-1)*form p l := by
  unfold form
  nlinarith only [ha,sq_nonneg (2*(p.q-1)*l+p.B)]

theorem curvature (he : vel p.make (-l*y,x)=0) (he' : vel p.make (-l*x,y)=0)
    (hn : x ≠ y) :
    det p.make (-l*y,x)=(x-y)*(p.d*l-p.C*x-p.q*l^2*(2*y+x)) := by
  have h := congrArg Prod.fst he
  have h' := congrArg Prod.fst he'
  simp [vel,hom,Raw.make] at h h'
  have ha : (x-y)*((p.C-p.q*l^2)*(x+y)+p.d*l+p.e)=0 := by
    linear_combination h-h'
  have hb := (mul_eq_zero.mp ha).resolve_left (sub_ne_zero.mpr hn)
  simp [det,Raw.make]
  linear_combination -x*hb

theorem energy (p : Raw) (l x y : ℝ) :
    p.d*l-p.C*x-p.q*l^2*(2*y+x) =
      tr p.make (-l*y,x)*l - x*form p l - (x-y)*l^2 := by
  simp [tr,Raw.make,form]; ring

theorem upper (ha : p.B^2+4*(1-p.q)*p.C < 0) (hq : p.q<0 ∨ 1<p.q) (hd : 0<p.d)
    (hz : vel p.make m=0) (hz' : vel p.make n=0)
    (hm : 0<m.2) (hxy : m.2<n.2) (hi : 0<det p.make m) (hj : 0<det p.make n) :
    0<tr p.make m ∨ 0<tr p.make n := by
  obtain ⟨u,x⟩ := m
  obtain ⟨v,y⟩ := n
  change 0<x at hm
  change x<y at hxy
  have hn := hm.trans hxy
  let l := p.g/(x*y)
  have he : l*(x*y)=p.g := div_mul_cancel₀ _ (mul_pos hm hn).ne'
  have hu : u= -l*y := by
    have h := congrArg Prod.snd hz
    simp [vel,hom,Raw.make] at h
    exact mul_right_cancel₀ hm.ne' (by linarith only [he,h])
  have hv : v= -l*x := by
    have h := congrArg Prod.snd hz'
    simp [vel,hom,Raw.make] at h
    exact mul_right_cancel₀ hn.ne' (by linarith only [he,h])
  rw [hu] at hz hi ⊢
  rw [hv] at hz' hj ⊢
  rw [curvature hz hz' hxy.ne] at hi
  rw [curvature hz' hz hxy.ne'] at hj
  have h₁ := neg_of_mul_pos_right hi (sub_nonpos.mpr hxy.le)
  have h₂ := pos_of_mul_pos_right hj (sub_nonneg.mpr hxy.le)
  have ha₀ : 0<(p.q-1)*p.C := by simpa [form] using definite ha 0
  have hal := definite ha l
  rcases hq with hq|hq
  · left
    have hc := neg_of_mul_pos_right ha₀ (by linarith only [hq])
    have hb := neg_of_mul_pos_right hal (by linarith only [hq])
    have hj : p.d*l<0 := by
      linarith only [h₁,mul_neg_of_neg_of_pos hc hm,
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hq.le (sq_nonneg l))
          (show 0≤2*y+x by linarith only [hm,hn])]
    have hl := neg_of_mul_neg_right hj hd.le
    rw [energy] at h₁
    apply pos_of_mul_neg_left _ hl.le
    linarith only [h₁,mul_neg_of_pos_of_neg hm hb,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxy.le) (sq_nonneg l)]
  right
  have hc := pos_of_mul_pos_right ha₀ (sub_nonneg.mpr hq.le)
  have hb := pos_of_mul_pos_right hal (sub_nonneg.mpr hq.le)
  have hj : 0<p.d*l := by
    linarith only [h₂,mul_pos hc hn,mul_nonneg (mul_nonneg (zero_lt_one.trans hq).le (sq_nonneg l))
      (show 0≤2*x+y by linarith only [hm,hn])]
  have hl := pos_of_mul_pos_right hj hd.le
  rw [energy] at h₂
  apply pos_of_mul_pos_left _ hl.le
  linarith only [h₂,mul_pos hn hb,mul_nonneg (sub_nonneg.mpr hxy.le) (sq_nonneg l)]

theorem partner (ha : p.B^2+4*(1-p.q)*p.C < 0) (hq : p.q<0 ∨ 1<p.q)
    (hd : 0<p.d) (hB : p.B<0) (hg : 0<(1+2*p.q)*p.g)
    (hz : vel p.make m=0) (hz' : vel p.make n=0)
    (hm : 0<m.2) (hne : m≠n) (hi : 0<det p.make m) (hj : 0<det p.make n)
    (ht : tr p.make m≤0) : 0<tr p.make n := by
  rcases lt_or_ge n.2 0 with hy|hy
  · have h : tr p.make n*n.2 = (p.d+p.B*n.2)*n.2-(1+2*p.q)*p.g := by
      have hu := congrArg Prod.snd hz'
      simp [vel,hom,Raw.make] at hu
      simp [tr,Raw.make]
      linear_combination (1+2*p.q)*hu
    apply pos_of_mul_neg_left _ hy.le
    rw [h];exact sub_neg.mpr ((mul_neg_of_pos_of_neg (add_pos hd (mul_pos_of_neg_of_neg hB hy)) hy).trans hg)
  have hn : 0<n.2 := by
    refine hy.lt_of_ne fun he => ?_
    have hu := congrArg Prod.snd hz'
    exact (right_ne_zero_of_mul hg.ne') (by simpa [vel,hom,Raw.make,←he] using hu)
  rcases lt_trichotomy m.2 n.2 with h|h|h
  · exact (upper ha hq hd hz hz' hm h hi hj).resolve_left ht.not_gt
  · exfalso
    apply hne
    refine Prod.ext (mul_right_cancel₀ hn.ne' ?_) h
    have hu := congrArg Prod.snd hz
    have hv := congrArg Prod.snd hz'
    simp [vel,hom,Raw.make,h] at hu hv
    linarith only [hu,hv]
  exact (upper ha hq hd hz' hz hn h hj hi).resolve_right ht.not_gt
end Chambers.Tests.Secant