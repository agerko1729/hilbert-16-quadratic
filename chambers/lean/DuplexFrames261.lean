import Duplex261

/-! Angular frames at infinity are available under regularity
on the equator alone. -/
open Set
noncomputable section
namespace Chambers.Frames
open Chambers.Affine
open Node.Elliptic (direct_tags)
variable {f g : Coeff} {M N : Matrix2} {u : Plane}

theorem transport (hp : Pushes M u f g) (hi : ¬badInfinity f) : ¬badInfinity g :=
  fun h => hi (hp.inverse.infinity h)

theorem horizontal_bounds (hf : ¬badInfinity f) (hz : f 9 = 0) : kappa f ≠ 0 ∧ disc f ≠ 0 := by
  have hd := ((infinity_regular_iff f).mp hf).2
  rw [horizontal_delta hz] at hd
  constructor <;> intro he <;> simp [he] at hd

theorem sigma_disc (hf : ¬badInfinity f) (hz : f 9 = 0) : sigma f * |disc f| = -disc f := by
  have hk := (horizontal_bounds hf hz).1
  unfold sigma angularTag Binary.angularClass
  change (if (if 0 < delta f then 3 else 1) = (1:ℕ) then (1:ℝ) else -1) * |disc f| = _
  simp only [horizontal_delta hz, mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hk)]
  by_cases hd : 0 < disc f
  · simp [hd,abs_of_pos hd]
  · simp [hd,abs_of_nonpos (le_of_not_gt hd)]

theorem finish_pos (hf : ¬badInfinity f) (hz : f 9 = 0) : 0 < determinant (finish f) := by
  obtain ⟨hk,hd⟩ := horizontal_bounds hf hz
  have he : determinant (finish f) =
      (kappa f)^2 / |kappa f| * (Real.sqrt |disc f| / 2) := by
    unfold determinant finish wedge stretch
    ring
  rw [he]
  positivity

theorem stretch_sq (hf : ¬badInfinity f) (hz : f 9 = 0) :
    sigma f * stretch f ^ 2 = -disc f / 4 := by
  have h₁ : (kappa f / |kappa f|)^2 = 1 := by
    rw [div_pow,sq_abs,div_self (pow_ne_zero _ (horizontal_bounds hf hz).1)]
  rw [stretch,mul_pow,h₁,one_mul,div_pow,Real.sq_sqrt (abs_nonneg _),←mul_div_assoc,
    sigma_disc hf hz]
  norm_num

theorem finish_identity (hf : ¬badInfinity f) (hz : f 9 = 0) (p : Plane) :
    canonical (sigma f) (act (finish f) p) = determinant (finish f) * ang f p := by
  have hs := stretch_sq hf hz
  obtain ⟨x,y⟩ := p
  rw [ang_cubic,hz]
  simp only [canonical,act,finish,determinant,wedge,Binary.cubic,disc,beta,kappa] at hs ⊢
  linear_combination stretch f * y^3 * hs

theorem finish_normal (hf : ¬badInfinity f) (hz : f 9 = 0) :
    AngularNormal (sigma f) (change (finish f) 0 f) := by
  have h := change_spec (finish f) 0 f (finish_pos hf hz).ne'
  apply (angular_iff _ _).2
  funext p
  rw [←act_inv (finish f) p h.nonsingular, h.angular, finish_identity hf hz]

theorem normalizer_spec (hf : ¬badInfinity f) {p : Plane} (hp : p ≠ 0) (he : ang f p = 0) :
    0 < determinant (normalizer f p) ∧ AngularNormal (sigma f) (change (normalizer f p) 0 f) := by
  let g := change (rotate p) 0 f
  have hm := rotate_pos hp
  have hM : Pushes (rotate p) 0 f g := change_spec _ _ _ hm.ne'
  have hg := transport hM hf
  have hz : g 9 = 0 := rotate_spec hp he
  have hn := finish_pos hg hz
  have hs : sigma f = sigma g := by unfold sigma; rw [(direct_tags hM hf hm).2]
  unfold normalizer
  rw [det_comp,←change_linear_comp hm.ne' hn.ne', hs]
  exact ⟨mul_pos hn hm,finish_normal hg hz⟩

theorem normalize (hf : ¬badInfinity f) : ∃ M : Matrix2, 0 < determinant M ∧
    AngularNormal (sigma f) (change M 0 f) := by
  obtain ⟨p,hp,ha⟩ := has_root f
  obtain ⟨hm,h⟩ := normalizer_spec hf hp ha
  exact ⟨_,hm,h⟩

open Chart
theorem horizontal_ne (h : AngularNormal (-1) f) (hf : ¬badInfinity f) : f 3 ≠ 0 := by
  intro he
  exact leading_of_good_infinity hf (1,0) (by norm_num) (by simp [hom,h.1,he])

theorem choose_rotation (h : AngularNormal (-1) f) (hf : ¬badInfinity f) (hl : leadingTag f ≠ -2) :
    ∃ M, Stabilizes (-1) M ∧ Distinguished (change M 0 f) := by
  have hp : Pushes shiftR 0 f (R f) := change_spec _ _ _ stable_right.direct.ne'
  have hq : Pushes shiftL 0 f (L f) := change_spec _ _ _ stable_left.direct.ne'
  have ha := horizontal_ne h hf
  have hb := horizontal_ne (stable_right.pushed hp h) (transport hp hf)
  have hc := horizontal_ne (stable_left.pushed hq h) (transport hq hf)
  have hn : ¬ (f 3 < 0 ∧ R f 3 < 0 ∧ L f 3 < 0) :=
    fun hh => hl (negative h hh.1 hh.2.1 hh.2.2)
  have hz : ¬ (0 < f 3 ∧ 0 < R f 3 ∧ 0 < L f 3) := by
    rintro ⟨h₁,h₂,h₃⟩
    obtain ⟨he,he'⟩ := rotated h
    linarith only [h₁,h₂,h₃,he,he']
  have hs : Distinguished f ∨ Distinguished (R f) ∨ Distinguished (L f) := by
    simp only [Distinguished,rr,rl,lr,ll,mul_neg_iff]
    grind
  rcases hs with hs|hs|hs
  · exact ⟨Id2,stable_id _,by rwa [change_id]⟩
  · exact ⟨shiftR,stable_right,hs⟩
  exact ⟨shiftL,stable_left,hs⟩

theorem select_frame (hf : ¬badInfinity f) (ht : angularTag f = 3) (hl : leadingTag f ≠ -2) :
    ∃ M, Chart.Frame f M := by
  obtain ⟨M,hm,h⟩ := Frames.normalize hf
  simp [sigma,ht] at h
  obtain ⟨S,hs,hg⟩ := choose_rotation h (transport (change_spec _ _ _ hm.ne') hf)
    (by rw [← (direct_tags (change_spec M 0 f hm.ne') hf hm).1]; exact hl)
  refine ⟨compose S M,by rw [det_comp]; exact mul_pos hs.direct hm,?_,?_⟩
  · rw [←change_linear_comp hm.ne' hs.direct.ne']
    exact hs.pushed (change_spec _ _ _ hs.direct.ne') h
  rwa [←change_linear_comp hm.ne' hs.direct.ne']

end Chambers.Frames