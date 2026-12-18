import Rates261
import Infinity261

/-!
# Images of pairs of ternary quadratic forms

If two forms have no common nonzero real zero then their nonzero
values never point in opposite directions. To see this, turn a
binary restriction over in three-space. The leading class of the
binary pair remains constant, but at the two ends it changes sign.
-/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ternary
open Lyap

def H (f : Coeff) (p : Space) := hom f p.1 p.2
def Regular (f : Coeff) := ∀ p : Space, p ≠ 0 → H f p ≠ 0

theorem scale (f : Coeff) (s : ℝ) (p : Space) : H f (s • p) = s^2 • H f p :=
  hom_scale f p.1 p.2 s

theorem neg (f : Coeff) (p : Space) : H f (-p) = H f p := by
  simpa using scale f (-1) p

theorem cont (f : Coeff) : Continuous (H f) := by unfold H hom; fun_prop

private theorem expansion (f : Coeff) (p q : Space) (x y : ℝ) :
    H f (x • p + y • q) =
      (Binary.quad (H f p).1 (homD f p q).1 (H f q).1 x y,
       Binary.quad (H f p).2 (homD f p q).2 (H f q).2 x y) := by
  ext <;> simp [H,hom,homD,Binary.quad] <;> ring

private lemma linearity (a b c : Space) (x y : ℝ) :
    vol (x • a + y • b) b c = x * vol a b c ∧
    vol a (x • a + y • b) c = y * vol a b c := by
  constructor <;> simp [vol,dot,cross] <;> ring

private lemma restrict_regular {f : Coeff} (hf : Regular f)
    {p q r : Space} (h : vol p q r ≠ 0) :
    ¬ Binary.Common (H f p).1 (homD f p q).1 (H f q).1
      (H f p).2 (homD f p q).2 (H f q).2 := by
  rintro ⟨x,y,hn,h₁,h₂⟩
  have he : H f (x • p + y • q) = 0 := by rw [expansion,h₁,h₂]; rfl
  have hh : x • p + y • q = 0 := by by_contra hm; exact hf _ hm he
  obtain ⟨ha,hb⟩ := linearity p q r x y
  rw [hh] at ha hb
  have za : vol 0 q r = 0 := by simp [vol,dot]
  have zb : vol p 0 r = 0 := by simp [vol,cross,dot]
  rcases hn with hx | hy
  · exact mul_ne_zero hx h (ha.symm.trans za)
  · exact mul_ne_zero hy h (hb.symm.trans zb)

private def roll (q r : Space) (t : ℝ) := (1-2*t) • q + (t*(1-t)) • r

private lemma vol_rotation (p q r : Space) (u v : ℝ) :
    vol p (u • q + v • r) (u • r - v • q) = (u^2+v^2) * vol p q r := by
  simp [vol,dot,cross]
  ring

private lemma roll_ne {p q r : Space} (h : vol p q r ≠ 0) (t : ℝ) :
    vol p (roll q r t) ((1-2*t) • r - (t*(1-t)) • q) ≠ 0 := by
  rw [roll,vol_rotation]
  apply mul_ne_zero _ h
  by_cases ht : 1-2*t = 0
  · have hh : t = 1/2 := by linarith
    norm_num [hh]
  · exact ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ht) (sq_nonneg _))

private theorem flip_class {a b c d e k : ℝ}
    (h : Binary.leadingClass a b c d e k = Binary.leadingClass a (-b) c d (-e) k) :
    0 ≤ Binary.resultant a b c d e k := by
  by_contra! hn
  have he : Binary.resultant a (-b) c d (-e) k = Binary.resultant a b c d e k := by
    unfold Binary.resultant; ring
  have ho : Binary.orient a (-b) c d (-e) k = -Binary.orient a b c d e k := by
    unfold Binary.orient; ring
  rcases lt_or_gt_of_ne (Binary.orient_ne_zero hn) with hs | hs <;>
    simp [Binary.leadingClass,he,ho,hn,hs,hs.not_gt] at h

def res (f : Coeff) (p q : Space) :=
  Binary.resultant (H f p).1 (homD f p q).1 (H f q).1 (H f p).2 (homD f p q).2 (H f q).2

theorem res_nonneg {f : Coeff} (hf : Regular f) {p q r : Space} (h : vol p q r ≠ 0) :
    0 ≤ res f p q := by
  have hV : Continuous (roll q r) := by unfold roll; fun_prop
  have hU : Continuous (fun t => homD f p (roll q r t)) := by unfold homD; fun_prop
  have hW : Continuous (fun t => H f (roll q r t)) := (cont f).comp hV
  have hP : Continuous (fun _t : ℝ => H f p) := continuous_const
  have hk := Binary.leadingClass_locallyConstant hP.fst hU.fst hW.fst hP.snd hU.snd hW.snd
    (fun t => restrict_regular hf (roll_ne h t))
  have hh := hk.apply_eq_of_preconnectedSpace (0:ℝ) (1:ℝ)
  have ha : roll q r 0 = q := by simp [roll]
  have hb : roll q r 1 = -q := by norm_num [roll]
  have hc : homD f p (-q) = -(homD f p q) := by ext <;> simp [homD] <;> ring
  apply flip_class
  simpa only [ha,hb,neg,hc,Prod.fst_neg,Prod.snd_neg] using hh

private theorem vol_self (p q : Space) : vol p q (cross p q) = dot (cross p q) (cross p q) := by
  unfold vol dot cross; dsimp only; ring

private lemma parallel {p q : Space} (h : cross p q = 0) :
    dot p p • q = dot p q • p := by
  have he : dot p p • q - dot p q • p = cross (cross p q) p := by
    ext <;> simp [dot,cross] <;> ring
  rw [h] at he
  have hz : cross 0 p = 0 := by simp [cross]
  exact sub_eq_zero.mp (he.trans hz)

private lemma inconsistent {a b d e t : ℝ} (ht : 0 < t)
    (hn : ¬ Binary.Common a b (-t*a) d e (-t*d))
    (hr : 0 ≤ Binary.resultant a b (-t*a) d e (-t*d)) : False := by
  have hid : Binary.resultant a b (-t*a) d e (-t*d) = -t * (a*e-b*d)^2 := by
    unfold Binary.resultant; ring
  have hh : Binary.resultant a b (-t*a) d e (-t*d) = 0 :=
    le_antisymm (hid.trans_le (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le)
      (sq_nonneg _))) hr
  rcases Binary.definite_of_no_common hn hh with h|h
  · nlinarith only [h,sq_nonneg b, mul_nonneg ht.le (sq_nonneg a)]
  · nlinarith only [h,sq_nonneg e, mul_nonneg ht.le (sq_nonneg d)]

theorem no_opposite {f : Coeff} (hf : Regular f)
    {p q : Space} (hp : p ≠ 0) {t : ℝ} (ht : 0 < t) :
    H f q ≠ (-t) • H f p := by
  intro he
  by_cases hu : cross p q = 0
  · have hm := congrArg (H f) (parallel hu)
    rw [scale,scale,he,smul_smul] at hm
    have hn : (dot p p)^2*(-t) = (dot p q)^2 :=
      (smul_left_injective ℝ (hf p hp)) hm
    have hz := mul_neg_of_pos_of_neg (sq_pos_of_pos (dot_pos hp)) (neg_neg_of_pos ht)
    linarith only [hn,hz,sq_nonneg (dot p q)]
  · have hd : vol p q (cross p q) ≠ 0 := by rw [vol_self]; exact (dot_pos hu).ne'
    have hn := restrict_regular hf hd
    have hr := res_nonneg hf hd
    unfold res at hr
    rw [he] at hn hr
    exact inconsistent ht hn hr

end Chambers.Ternary
