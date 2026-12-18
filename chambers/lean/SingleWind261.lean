import SingleSource261

/-! The leftmost positive-index root is the only root in
the upper half-plane if it repels. Its angular motion is
positive and every tangency there points inward. -/
open Set
noncomputable section
namespace Chambers.Single
open Chambers.Affine Chart
variable {f : Coeff} {p q : Plane}

def lin (f : Coeff) (p : Plane) (t : ℝ) := (act (jac f p) (t,1)).1
def top (f : Coeff) (t : ℝ) := (hom f (t,1) 0).1
def slope (p : Plane) (t : ℝ) := p.2*t+p.1
def curl (f : Coeff) (p : Plane) (t : ℝ) := t*slope p t-lin f p t

theorem parts (h : Rect f) (p : Plane) (t : ℝ) :
    act (jac f p) (t,1) = (lin f p t,slope p t) ∧ hom f (t,1) 0 = (top f t,t) := by
  obtain ⟨a,b,c,d,e⟩ := h
  constructor
  · refine Prod.ext rfl ?_; simp [act,jac,slope,a,b,c,d,e]
  refine Prod.ext rfl ?_; simp [hom,c,d,e]

theorem motion (h : Rect f) (hp : vel f p = 0) (t s : ℝ) :
    vel f (p+s • (t,1)) = (s*(lin f p t+s*top f t),s*(slope p t+s*t)) := by
  obtain ⟨ha,hb⟩ := parts h p t
  rw [Axes.quadratic_ray hp,ha,hb]
  rfl

theorem force (h : Rect f) (p : Plane) (t : ℝ) :
    slope p t*(tr f p-slope p t) = det f p-p.2*curl f p t := by
  obtain ⟨a,b,c,d,e⟩ := h
  simp [slope,curl,lin,act,jac,tr,det,a,b,c,d,e]; ring

theorem lead (h : Model f) (t : ℝ) : 0 < t^2-top f t := by
  have he := h.angular (t,1) zero_lt_one
  unfold ang at he
  rw [(parts h.rect 0 t).2] at he
  nlinarith only [he]

theorem unique (h : Model f) (hp : First f p) (hq : vel f q = 0) (hy : 0 ≤ q.2) : q = p := by
  have ha := h.rect.xy hp.source.1
  have hb := h.rect.xy hq
  obtain ⟨hq',he⟩ := h.rect.point hq h.a.ne'
  have hv := (h.rect.root hq').mp (he ▸ hq)
  rcases lt_trichotomy q.1 p.1 with hx|hx|hx
  · exact ((hp.before _ hx).ne' hv).elim
  · rw [he,hx,←(h.rect.point hp.source.1 h.a.ne').2]
  have hz : q.2 ≠ 0 := right_ne_zero_of_mul (hb.trans_ne (neg_ne_zero.mpr h.a.ne'))
  have hpos := hy.lt_of_ne' hz
  have hk : p.2 < q.2 := by
    by_contra! ht
    linarith only [ha,hb,mul_lt_mul_of_pos_right hx hpos,mul_le_mul_of_nonpos_left ht hp.west.le]
  let s := q.2-p.2
  let t := (q.1-p.1)/s
  have hs : 0 < s := sub_pos.mpr hk
  have ht : 0 < t := div_pos (sub_pos.mpr hx) hs
  have he : q = p+s • (t,1) := by
    apply Prod.ext
    · change q.1 = p.1+s*t; rw [show s*t = q.1-p.1 from mul_div_cancel₀ _ hs.ne']; ring
    simp [s]
  rw [he,motion h.rect hp.source.1] at hq
  have hu := (mul_eq_zero.mp (congrArg Prod.fst hq)).resolve_left hs.ne'
  have hv := (mul_eq_zero.mp (congrArg Prod.snd hq)).resolve_left hs.ne'
  have h₀ : slope p t < 0 := by linarith only [hv,mul_pos hs ht]
  have h₁ : curl f p t < 0 := by
    rw [show curl f p t = -s*(t^2-top f t) by unfold curl; linear_combination t*hv-hu]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hs) (lead h t)
  have hx' := mul_neg_of_neg_of_pos h₀ (sub_pos.mpr (h₀.trans hp.source.2.2))
  rw [force h.rect] at hx'
  exact (hx'.not_gt (sub_pos.mpr ((mul_neg_of_pos_of_neg hp.above h₁).trans hp.source.2.1))).elim

theorem drift (h : Model f) (hp : First f p) (hx : q.1 < p.1) (hy : (vel f q).2 = 0) :
    0 < (vel f q).1 := by
  have he := hp.before _ hx
  rw [h.rect.transverse] at hy
  have hh : q.1^2*(vel f q).1 = quartic f q.1 := by
    unfold vel hom quartic
    linear_combination (f 2*q.1 + f 4*q.1^2+f 5*(q.1*q.2-f 6))*hy
  exact pos_of_mul_pos_right (hh.symm ▸ he) (sq_nonneg _)

theorem wind (h : Model f) (hp : First f p) (t : ℝ) (hs : 0 < slope p t) :
    lin f p t*t-slope p t*top f t < 0 := by
  have ht : 0 < t := by
    have he : 0 < p.2*t := by unfold slope at hs; linarith only [hs,hp.west]
    exact pos_of_mul_pos_right he hp.above.le
  let s := -slope p t/t
  have hu : s < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hs) ht
  have he : s*t = -slope p t := div_mul_cancel₀ _ ht.ne'
  let q := p+s • (t,1)
  have hx : q.1 < p.1 := by change p.1+s*t<p.1; linarith only [hs,he]
  have hm := motion h.rect hp.source.1 t s
  change vel f q = _ at hm
  have hy : (vel f q).2 = 0 := by rw [hm,he,add_neg_cancel,mul_zero]
  have hv := drift h hp hx hy
  rw [hm] at hv
  have hn := mul_neg_of_neg_of_pos (neg_of_mul_pos_right hv hu.le) ht
  rw [show (lin f p t + s*top f t)*t = lin f p t*t-slope p t*top f t
    by linear_combination (top f t)*he] at hn
  exact hn

theorem positive (h : Model f) (hp : First f p) (t : ℝ) : 0 < curl f p t := by
  by_contra! he
  have ht := force h.rect p t
  have hpos : 0 < slope p t*(tr f p-slope p t) := by
    linarith only [ht,hp.source.2.1,mul_nonpos_of_nonneg_of_nonpos hp.above.le he]
  have hs : 0 < slope p t := by
    rcases mul_pos_iff.mp hpos with h|h
    · exact h.1
    linarith only [h.1,h.2,hp.source.2.2]
  have hv := wind h hp t hs
  have ht : 0 < t := pos_of_mul_pos_right (by unfold slope at hs; linarith only [hs,hp.west]) hp.above.le
  unfold curl at he
  nlinarith only [hv,mul_pos hs (lead h t),mul_nonpos_of_nonneg_of_nonpos ht.le he]

end Chambers.Single
