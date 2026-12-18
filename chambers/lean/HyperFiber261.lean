import HyperChoose261

/-! Convex fibers of residual quadratics. In the four-root
case the same polynomial works in every sign sector. Its value
at each marked root is one quarter of that root times its
signed separation from the other root. -/
open Set
noncomputable section
namespace Chambers.Duet.Hyper.Data
variable {w z : Data} {t : ℝ}

def mix (a b t : ℝ) := (1-t)*a+t*b
def mid (w : Data) : Data :=
  if w.k < 1 then {w with r := -3*(w.x+w.y)/4, s := w.x*w.y/2} else {w with r := 0,s := 1}

def interp (w z : Data) (t : ℝ) : Data :=
  ⟨mix w.k z.k t,mix w.x z.x t,mix w.y z.y t,mix w.a z.a t,mix w.r z.r t,mix w.s z.s t⟩
def fiber (w z : Data) (t : ℝ) : Data := {w with r := mix w.r z.r t,s := mix w.s z.s t}

theorem Setup.split (_h : Setup w) (hs : w.x*w.y < 0) :
    0 < w.x*(w.x-w.y) ∧ 0 < w.y*(w.y-w.x) := by
  constructor
  · nlinarith only [hs,sq_nonneg w.x]
  · nlinarith only [hs,sq_nonneg w.y]

theorem Setup.middle (h : Setup w) (ho : w.x*w.y < 0 ∨ w.y < w.x)
    (hs : w.k < 1 ∨ 1 < w.k ∧ w.x*w.y < 0) : Shape w.mid := by
  rcases hs with hs|⟨hs,hxy⟩
  · rw [mid,ite_eq_left hs]
    refine ⟨⟨h.hk,h.hx,h.hy,h.hn,h.ha⟩,.inl ⟨hs,?_⟩,?_,?_,ho⟩
    · change 0 < w.x*w.y*(w.x*w.y/2)
      nlinarith only [sq_pos_of_ne_zero (mul_ne_zero h.hx h.hy)]
    · unfold Q
      dsimp only
      nlinarith only [sq_pos_of_ne_zero (mul_ne_zero h.hx (sub_ne_zero.mpr h.hn.symm))]
    unfold Q
    dsimp only
    nlinarith only [sq_pos_of_ne_zero (mul_ne_zero h.hy (sub_ne_zero.mpr h.hn))]
  rw [mid,ite_eq_right hs.not_gt]
  refine ⟨⟨h.hk,h.hx,h.hy,h.hn,h.ha⟩,.inr ⟨hs,hxy,by norm_num [gap]⟩,?_,?_,ho⟩
  · exact mul_pos (h.split hxy).1 (by simp [Q]; positivity)
  exact mul_pos (h.split hxy).2 (by simp [Q]; positivity)

theorem Shape.middle (h : Shape w) : Shape w.mid :=
  h.toSetup.middle h.order (h.side.imp And.left fun hh => ⟨hh.1,hh.2.1⟩)

theorem Shape.dilate (h : Shape w) (h' : Shape z)
    (hk : z.k = w.k) (hx : z.x = w.x) (hy : z.y = w.y) (ht : t ∈ Icc 0 1) : Shape (fiber w z t) := by
  have hm (a b : ℝ) (h₁ : 0 < a*w.Q b) (h₂ : 0 < a*z.Q b) : 0 < a*(fiber w z t).Q b := by
    have he : a*(fiber w z t).Q b = mix (a*w.Q b) (a*z.Q b) t := by unfold Q fiber mix; ring
    rw [he]; exact mix_pos h₁ h₂ ht
  have ha := h'.first
  have hb := h'.second
  have hc := h'.side
  rw [hx,hy] at ha hb hc
  rw [hk] at hc
  refine ⟨⟨h.hk,h.hx,h.hy,h.hn,h.ha⟩,?_,hm _ _ h.first ha,hm _ _ h.second hb,h.order⟩
  rcases h.side with hs|hs
  · rcases hc with hd|hd
    swap; exact (hs.1.not_gt hd.1).elim
    left
    refine ⟨hs.1,?_⟩
    change 0 < w.x*w.y*mix w.s z.s t
    unfold mix
    nlinarith only [mix_pos hs.2 hd.2 ht]
  rcases hc with hd|hd
  · exact (hs.1.not_gt hd.1).elim
  right
  refine ⟨hs.1,hs.2.1,?_⟩
  have he : (fiber w z t).gap = mix w.gap z.gap t - t*(1-t)*(w.r-z.r)^2 := by
    unfold gap fiber mix
    ring
  rw [he]
  exact sub_neg_of_lt ((Duet.Row.mix_neg hs.2.2 hd.2.2 ht).trans_le
    (mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg _)))

theorem Shape.collapse (h : Shape w) (ht : t ∈ Icc 0 1) : Shape (fiber w w.mid t) :=
  h.dilate h.middle (by unfold mid; split_ifs <;> rfl)
    (by unfold mid; split_ifs <;> rfl) (by unfold mid; split_ifs <;> rfl) ht

end Chambers.Duet.Hyper.Data
