import BendRaise261
open Set
noncomputable section
namespace Chambers.Flank.Slopes
variable {w : Slopes} {g x y : ℝ} (h : w.Sector g)
include h
theorem Sector.large (hx : 2<x) (hs : w.k*(1+x)/2<w.S x) (hb : 3<w.b x)
    (ha : (w.A g)^2<w.coef*(w.u*x)*(w.k/2)^2) : w.Clear g x := by
  have hp : 0<x := by linarith only [hx]
  have hu := add_pos zero_lt_one hp
  have he := half_pos (mul_pos h.k hu)
  have hh := he.trans hs
  refine ⟨hp,hh,?_,?_⟩
  · have hm : (w.k/2)^2<(w.S x)^2/(1+x)^2 := by
      apply (lt_div_iff₀ (sq_pos_of_pos hu)).mpr
      rw [←mul_pow,div_mul_eq_mul_div]
      exact pow_lt_pow_left₀ hs he.le (by decide)
    have hd := mul_pos (zero_lt_one.trans h.u) hp
    have hn : w.u*x*(w.k/2)^2≤w.radius x := by
      rw [radius,mul_div_assoc]
      exact mul_le_mul (show w.u*x≤w.a x by unfold a;linarith) hm.le (sq_nonneg _) (add_pos zero_lt_one hd).le
    rw [mul_assoc] at ha
    exact ha.trans_le (mul_le_mul_of_nonneg_left hn h.coef.le)
  have hr (s:ℝ) (hs:3<s) : 1/(1+s)<1/4 := by
    apply (div_lt_iff₀ (by linarith : 0<1+s)).mpr;linarith
  have hd : 3<w.c x := hb.trans (h.good hp hh).lower
  have hk : 1/2<w.cost x := by unfold cost;linarith only [hr _ hb,hr _ hd,h.index]
  have hw := mul_lt_mul_of_pos_left hk hp
  linarith only [one_div_pos.mpr (zero_lt_one.trans h.u),hx,hw]

theorem Sector.exists_height : ∃x,w.Clear g x := by
  have hd := mul_pos (mul_pos h.coef (zero_lt_one.trans h.u)) (sq_pos_of_pos (half_pos h.k))
  obtain ⟨x,hx⟩ := exists_gt (max (max 2 ((w.k-4*w.j)/w.k))
    (max ((3-2*w.e*w.j)/(w.e*w.k)) ((w.A g)^2/(w.coef*w.u*(w.k/2)^2))))
  rw [max_lt_iff,max_lt_iff,max_lt_iff] at hx
  refine ⟨x,h.large hx.1.1 ?_ ?_ ?_⟩
  · unfold S;linarith only [(div_lt_iff₀ h.k).mp hx.1.2]
  · unfold b S;linarith only [(div_lt_iff₀ (mul_pos h.left h.k)).mp hx.2.1]
  linarith only [(div_lt_iff₀ hd).mp hx.2.2]

theorem Sector.extend {f : Coeff} (hx : w.Clear g x) (hy : w.Clear g y)
    (hf : (h.prime hx).route.Chooses f) : (h.prime hy).route.Chooses f := by
  let W := Icc (min x y) (max x y)
  let : PreconnectedSpace W := Subtype.preconnectedSpace isPreconnected_Icc
  have hw : Well.Family (fun t:W=>w.F g t) := by
    constructor <;>simp only [F,a,b,c,S] <;>fun_prop
  have hmin : w.Clear g (min x y) := by rcases min_choice x y with hs|hs <;>rw [hs] <;> assumption
  have hu (t:W) := h.prime (h.raise hmin t.2.1)
  let t : W := ⟨x,min_le_left _ _,le_max_left _ _⟩
  let u : W := ⟨y,min_le_right _ _,le_max_right _ _⟩
  exact hw.link hu (x:=t) (y:=u) isPreconnected_univ hf
end Chambers.Flank.Slopes