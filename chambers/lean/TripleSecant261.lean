import SweepTilt261
import TrioFrame261
import TiltNode261

/-! Secant alignment without excluding additional equilibria. -/
open Set
noncomputable section
namespace Chambers.Chart.Tilt
open Chambers.Affine AlignTrio
variable {f : Coeff} {p q z : Plane} {t : ℝ}

structure Secant (f : Coeff) (p q : Plane) : Prop where
  form : Form f
  first : p ∈ marks f
  second : q ∈ marks f
  nx : q.1 ≠ p.1
  ny : q.2 ≠ p.2

theorem Secant.make (hc : Form f) (ha : f 6 ≠ 0) (hp : p ∈ marks f)
    (hq : q ∈ marks f) (hn : q ≠ p) : Secant f p q := by
  have ex := hc.1.xy hp.1
  have ey := hc.1.xy hq.1
  have hx : p.1 ≠ 0 := (hc.1.point hp.1 ha).1
  have hy : p.2 ≠ 0 := by intro he; rw [he,mul_zero] at ex; exact ha (by linarith only [ex])
  refine ⟨hc,hp,hq,?_,?_⟩
  · intro he; rw [he] at ey
    exact hn (Prod.ext he (mul_left_cancel₀ hx (by linarith only [ex,ey])))
  intro he; rw [he] at ey
  exact hn (Prod.ext (mul_right_cancel₀ hy (by linarith only [ex,ey])) he)

theorem Secant.correct (hc : Form f) (ha : f 6 ≠ 0) (hp : Correct f p q) : Secant f p q :=
  make hc ha ⟨hp.1.1,hp.1.2.1⟩ ⟨hp.2.1,hp.2.2.1⟩ hp.ne

theorem Secant.angle (h : Secant f p q) (t : ℝ) :
    ang (move f t) (q-p) = (short f p q-t)*(q.1-p.1)*(q.2-p.2)^2 := by
  have hx := sub_ne_zero.mpr h.nx
  have hy := sub_ne_zero.mpr h.ny
  rw [spec h.form.1]
  simp [ang,hom,short]; field_simp; ring

theorem Secant.original (h : Secant f p q) :
    ang f (q-p) = short f p q*(q.1-p.1)*(q.2-p.2)^2 := by
  simpa [stationary] using h.angle 0

theorem Secant.aligned (h : Secant f p q) :
    let g := move f (short f p q)
    (p.1-q.1)*tr g p = (p.1-q.1)^2+det f p ∧
    (q.1-p.1)*tr g q = (q.1-p.1)^2+det f q := by
  let g := move f (short f p q)
  have hv : q-p ≠ 0 := sub_ne_zero.mpr fun he => h.nx (congrArg Prod.fst he)
  have hx := sub_ne_zero.mpr h.nx
  have hy := sub_ne_zero.mpr h.ny
  have he : hom g (q-p) 0 = (q.1-p.1) • (q-p) := by
    unfold g
    rw [spec h.form.1]
    ext <;> simp [hom,short]
    field_simp; ring
  have hs : zeros g = zeros f := fixed f _
  obtain ⟨hu,ht⟩ := secant (hs.symm.subset h.first.1) (hs.symm.subset h.second.1)
  rw [he,←neg_smul,neg_sub] at hu
  rw [he] at ht
  have ha := charpoly hv hu
  have hb := charpoly hv ht
  rw [index] at ha hb
  exact ⟨ha,hb⟩

theorem Secant.forward (h : Secant f p q) (hx : q.1 < p.1) :
    let g := move f (short f p q)
    Large f p (tr g p) ∧ Large f q (-tr g q) := by
  obtain ⟨ha,hb⟩ := h.aligned
  refine ⟨positive_root (sub_pos.mpr hx) h.first.2 ha,?_⟩
  apply positive_root (sub_pos.mpr hx) h.second.2
  nlinarith only [hb]

theorem Secant.target (h : Secant f p q) (hx : q.1 < p.1) (hs : Correct f p q)
    (ht : ∃ r ≥ (1:ℝ), r*t = short f p q) : Target f t p ∧ Target f t q := by
  obtain ⟨r,hr,he⟩ := ht
  obtain ⟨hp,hq⟩ := h.forward hx
  rw [←he] at hp hq
  exact ⟨⟨r,hr,mul_pos hs.1.2.2 hp.1,hp.2⟩,r,hr,mul_pos_of_neg_of_neg hs.2.2.2 (neg_pos.mp hq.1),
    by simpa only [neg_sq] using hq.2⟩

theorem Secant.matched (h : Secant f p q) (hx : q.1 < p.1) :
    Correct (move f (short f p q)) p q ∧ ang (move f (short f p q)) (q-p) = 0 := by
  obtain ⟨hp,hq⟩ := h.forward hx
  have he := fixed f (short f p q)
  exact ⟨⟨⟨he.symm.subset h.first.1,by rw [index]; exact h.first.2,hp.1⟩,
    ⟨he.symm.subset h.second.1,by rw [index]; exact h.second.2,neg_pos.mp hq.1⟩⟩,
    by rw [h.angle,sub_self,zero_mul,zero_mul]⟩

theorem Secant.reverse (h : Secant f p q) (hx : p.1 < q.1) (hs : Correct f p q) :
    p.1 < 0 ∧ 0 < q.1 ∧ short f p q*p.2 < 0 := by
  obtain ⟨ha,hb⟩ := h.aligned
  let t := short f p q
  rw [rate h.form.1] at ha hb
  have hp' := neg_of_mul_pos_right
    (show 0 < (p.1-q.1)*(tr f p+t*p.2) by rw [ha]; exact add_pos_of_nonneg_of_pos (sq_nonneg _) h.first.2)
    (sub_nonpos.mpr hx.le)
  have hq' := pos_of_mul_pos_right
    (show 0 < (q.1-p.1)*(tr f q+t*q.2) by rw [hb]; exact add_pos_of_nonneg_of_pos (sq_nonneg _) h.second.2)
    (sub_nonneg.mpr hx.le)
  have h₁ : t*p.2 < 0 := by linarith only [hs.1.2.2,hp']
  have h₂ : 0 < t*q.2 := by linarith only [hs.2.2.2,hq']
  have he : p.1*(t*p.2) = q.1*(t*q.2) := by
    linear_combination t*(h.form.1.xy hs.1.1) - t*(h.form.1.xy hs.2.1)
  refine ⟨?_,?_,h₁⟩
  · by_contra! hh
    exact (mul_pos (hh.trans_lt hx) h₂).not_ge (he ▸ mul_nonpos_of_nonneg_of_nonpos hh h₁.le)
  by_contra! hh
  exact (mul_pos_of_neg_of_neg (hx.trans_le hh) h₁).not_ge (he.symm ▸ mul_nonpos_of_nonpos_of_nonneg hh h₂.le)

end Chambers.Chart.Tilt