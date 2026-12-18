import AffinePath261
import Directions261

/-! The two normal forms of a simple real angular cubic. The change
of frame has positive determinant, so the normalized field is in
the same chamber in the full coefficient space. -/
open Set Function
noncomputable section
namespace Chambers.Affine

variable {M N : Matrix2} {u v : Plane} {f g h : Coeff}

theorem det_inv_pos (hm : 0 < determinant M) : 0 < determinant (inv M) := by
  have he := det_comp M (inv M)
  rw [comp_inv M hm.ne',show determinant Id2 = 1 by norm_num [determinant,wedge,Id2]] at he
  exact pos_of_mul_pos_right (he ▸ zero_lt_one) hm.le

theorem ext_comp (M N : Matrix2) (u v : Plane) (z : Space) :
    extFrame (compose M N) (act M v+u) z = extFrame M u (extFrame N v z) := by
  simp only [ext_apply,act_add,act_comp,act_scale,smul_add,add_assoc]

theorem Pushes.comp (hfg : Pushes M u f g) (hgh : Pushes N v g h) :
    Pushes (compose N M) (act N u + v) f h := by
  refine ⟨by rw [det_comp]; exact mul_ne_zero hgh.nonsingular hfg.nonsingular,?_⟩
  intro z
  rw [ext_comp, hgh.action, hfg.action,act_comp]

theorem change_comp (hm : determinant M ≠ 0) (hn : determinant N ≠ 0) :
    change N v (change M u f) = change (compose N M) (act N u + v) f :=
  let h := (change_spec _ _ _ hm).comp (change_spec _ _ _ hn)
  h.unique (change_spec _ _ _ h.nonsingular)

theorem change_linear_comp (hm : determinant M ≠ 0) (hn : determinant N ≠ 0) :
    change N 0 (change M 0 f) = change (compose N M) 0 f := by
  rw [change_comp hm hn, act_zero,add_zero]

theorem linear_reverse (hm : determinant M ≠ 0) (f : Coeff) :
    change (inv M) 0 (change M 0 f) = f := by
  rw [change_linear_comp hm (inv_nondegenerate _ hm),inv_comp _ hm,change_id]

theorem linear_regular_tag (hf : f ∈ U) (hm : 0 < determinant M) (u : Plane) :
    angularTag f = angularTag (change M u f) ∧ leadingTag f = leadingTag (change M u f) :=
  tags_eq (a := ⟨f,hf⟩) (b := ⟨change M u f,(change_U hm.ne' f).2 hf⟩)
    (mk_eq_of_joined (joined_change hm u hf).joined_subtype)

def rotate (p : Plane) : Matrix2 := ((p.1,-p.2),(p.2,p.1))
theorem rotate_pos {p : Plane} (hp : p ≠ 0) : 0 < determinant (rotate p) := by
  have h := sq_pos hp
  unfold determinant rotate wedge sq at *
  linarith only [h]

theorem has_root (f : Coeff) : ∃ p : Plane, p ≠ 0 ∧ ang f p = 0 := by
  by_cases h : f 9 = 0
  · exact ⟨(1,0),by simp,by simp [ang,hom,h]⟩
  obtain ⟨x,hx⟩ := Binary.real_root (b := f 10-f 3) (c := f 11-f 4) (d := -f 5) h
  exact ⟨(x,1),by simp, by rw [ang_cubic,hx]⟩

theorem rotate_spec {p : Plane} (hp : p ≠ 0) (ha : ang f p = 0) :
    change (rotate p) 0 f 9 = 0 := by
  let g := change (rotate p) 0 f
  have he := (change_spec (rotate p) 0 f (rotate_pos hp).ne').angular p
  have hm : act (rotate p) p = (sq p,0) := by ext <;> simp [rotate,act,sq] <;> ring
  rw [hm,ha,mul_zero] at he
  have hh : g 9 * (sq p)^3 = 0 := by
    change ang g (sq p,0) = 0 at he
    rw [ang_cubic] at he
    simpa [Binary.cubic] using he
  exact (mul_eq_zero.mp hh).resolve_right (pow_ne_zero _ (sq_pos hp).ne')

def canonical (σ : ℝ) (p : Plane) : ℝ := p.2*(p.1^2 + σ*p.2^2)
def AngularNormal (σ : ℝ) (f : Coeff) : Prop :=
  f 9 = 0 ∧ f 10 = 1 + f 3 ∧ f 11 = f 4 ∧ f 5 = -σ

theorem angular_iff (σ : ℝ) (f : Coeff) : AngularNormal σ f ↔ ang f = canonical σ := by
  constructor
  · rintro ⟨ha,hb,hc,hd⟩
    funext p
    simp [ang,hom,canonical,ha,hb,hc,hd]
    ring
  · intro h
    have ha := congrFun h (1,0)
    have hd := congrFun h (0,1)
    have hp := congrFun h (1,1)
    have hn := congrFun h (-1,1)
    simp [ang,hom,canonical] at ha hd hp hn
    exact ⟨ha, by linarith, by linarith, by linarith⟩

def sigma (f : Coeff) : ℝ := if angularTag f = 1 then 1 else -1
def kappa (f : Coeff) := f 10 - f 3
def beta (f : Coeff) := f 11 - f 4
def disc (f : Coeff) := beta f ^ 2 + 4*kappa f*f 5

theorem horizontal_delta (hz : f 9 = 0) : delta f = kappa f^2 * disc f := by
  simp [delta, Binary.delta,hz,kappa,beta,disc]
  ring

theorem horizontal_bounds (hf : f ∈ U) (hz : f 9 = 0) : kappa f ≠ 0 ∧ disc f ≠ 0 := by
  have hd := delta_ne_zero hf
  rw [horizontal_delta hz] at hd
  constructor <;> intro he <;> simp [he] at hd

theorem sigma_disc (hf : f ∈ U) (hz : f 9 = 0) : sigma f * |disc f| = -disc f := by
  have hk := (horizontal_bounds hf hz).1
  unfold sigma angularTag Binary.angularClass
  change (if (if 0 < delta f then 3 else 1) = (1:ℕ) then (1:ℝ) else -1) * |disc f| = _
  simp only [horizontal_delta hz, mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hk)]
  by_cases hd : 0 < disc f
  · simp [hd,abs_of_pos hd]
  · simp [hd,abs_of_nonpos (le_of_not_gt hd)]

/-- The transverse scale has the sign of the horizontal dilation. -/
def stretch (f : Coeff) := kappa f / |kappa f| * (Real.sqrt |disc f| / 2)
def finish (f : Coeff) : Matrix2 := ((kappa f,0),(beta f/2,stretch f))

theorem finish_pos (hf : f ∈ U) (hz : f 9 = 0) : 0 < determinant (finish f) := by
  obtain ⟨hk,hd⟩ := horizontal_bounds hf hz
  have he : determinant (finish f) =
      (kappa f)^2 / |kappa f| * (Real.sqrt |disc f| / 2) := by
    unfold determinant finish wedge stretch
    ring
  rw [he]
  positivity

theorem stretch_sq (hf : f ∈ U) (hz : f 9 = 0) :
    sigma f * stretch f ^ 2 = -disc f / 4 := by
  have h₁ : (kappa f / |kappa f|)^2 = 1 := by
    rw [div_pow,sq_abs,div_self (pow_ne_zero _ (horizontal_bounds hf hz).1)]
  rw [stretch,mul_pow,h₁,one_mul,div_pow,Real.sq_sqrt (abs_nonneg _),←mul_div_assoc,
    sigma_disc hf hz]
  norm_num

theorem finish_identity (hf : f ∈ U) (hz : f 9 = 0) (p : Plane) :
    canonical (sigma f) (act (finish f) p) = determinant (finish f) * ang f p := by
  have hs := stretch_sq hf hz
  obtain ⟨x,y⟩ := p
  rw [ang_cubic,hz]
  simp only [canonical,act,finish,determinant,wedge,Binary.cubic,disc,beta,kappa] at hs ⊢
  linear_combination stretch f * y^3 * hs

theorem finish_normal (hf : f ∈ U) (hz : f 9 = 0) :
    AngularNormal (sigma f) (change (finish f) 0 f) := by
  have h := change_spec (finish f) 0 f (finish_pos hf hz).ne'
  apply (angular_iff _ _).2
  funext p
  rw [←act_inv (finish f) p h.nonsingular, h.angular, finish_identity hf hz]

def normalizer (f : Coeff) (p : Plane) : Matrix2 :=
  compose (finish (change (rotate p) 0 f)) (rotate p)

theorem normalizer_spec (hf : f ∈ U) {p : Plane} (hp : p ≠ 0) (he : ang f p = 0) :
    0 < determinant (normalizer f p) ∧ AngularNormal (sigma f) (change (normalizer f p) 0 f) := by
  let g := change (rotate p) 0 f
  have hm := rotate_pos hp
  have hg : g ∈ U := (change_U hm.ne' f).2 hf
  have hz : g 9 = 0 := rotate_spec hp he
  have hn := finish_pos hg hz
  have hs : sigma f = sigma g := by unfold sigma; rw [(linear_regular_tag hf hm 0).1]
  unfold normalizer
  rw [det_comp,←change_linear_comp hm.ne' hn.ne', hs]
  exact ⟨mul_pos hn hm,finish_normal hg hz⟩

theorem normalize (hf : f ∈ U) : ∃ M : Matrix2, 0 < determinant M ∧
    AngularNormal (sigma f) (change M 0 f) ∧ JoinedIn U f (change M 0 f) := by
  obtain ⟨p,hp,ha⟩ := has_root f
  obtain ⟨hm,h⟩ := normalizer_spec hf hp ha
  exact ⟨_,hm,h,joined_change hm 0 hf⟩

end Chambers.Affine
