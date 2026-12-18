import TiltPath261
import ChartTest261

/-! Continuous choices of a shear giving two nodes of opposite
stability. They use a large shear for opposite ordinate signs
and secant alignment for equal signs. -/
open Set
noncomputable section
namespace Chambers.Chart.Tilt
open Chambers.Affine
variable {f : Coeff} {p q : Plane} {t : ℝ}

structure Base (f : Coeff) (p q : Plane) : Prop where
  form : Form f
  first : p ∈ marks f
  second : q ∈ marks f
  other : ∀ v ∈ zeros f, v ≠ p → v ≠ q → det f v < 0
  nx : q.1 ≠ p.1
  ny : q.2 ≠ p.2

structure Nodes (f : Coeff) (p q : Plane) : Prop where
  pair : Duet.Pair f p q
  nofocus : Nonfocal f
  form : Form f

theorem Nodes.regular (h : Nodes f p q) : f ∈ U :=
  h.nofocus.regular h.form.infty.1 (fun v hv hd => h.pair.finite ⟨v,hv,.inl hd⟩)

theorem Nodes.vacant (h : Nodes f p q) : Wheel.NoOrbit f :=
  fun _ _ => (h.nofocus.clear h.form.infty.1 (simple_of_mem h.regular)).no_orbit

def Large (f : Coeff) (p : Plane) (t : ℝ) :=
  0 < t ∧ 4*det f p ≤ t^2

theorem Base.nodes (h : Base f p q) (hu : Large f p (tr (move f t) p))
    (hv : Large f q (-tr (move f t) q)) : Nodes (move f t) p q := by
  let g := move f t
  have he := fixed f t
  have hs : Duet.Pair g p q := by
    refine ⟨⟨he.symm.subset h.first.1,by rw [index]; exact h.first.2,hu.1⟩,
      ⟨he.symm.subset h.second.1,by rw [index]; exact h.second.2,neg_pos.mp hv.1⟩,?_⟩
    intro z hz hp hq
    rw [index]; exact h.other z (he.subset hz) hp hq
  refine ⟨hs,?_,Tilt.form h.form t⟩
  intro r hr
  rcases lt_or_ge (det g r) 0 with hd|hd
  · exact (mul_neg_of_pos_of_neg (by norm_num) hd).le.trans (sq_nonneg _)
  rw [index]
  rcases hs.positive hr hd with rfl|rfl
  · exact hu.2
  simpa only [neg_sq] using hv.2

def need (f : Coeff) (p : Plane) := |tr f p|+2*Real.sqrt (det f p)+1
def long (f : Coeff) (p q : Plane) := need f p/p.2-need f q/q.2

theorem need_pos (f : Coeff) (p : Plane) : 0 < need f p := by unfold need; positivity

theorem stretch (h : p.2*q.2 < 0) : need f p < long f p q*p.2 := by
  have hp := left_ne_zero_of_mul h.ne
  have hq := right_ne_zero_of_mul h.ne
  have ht : p.2/q.2 < 0 := div_neg_iff.mpr (mul_neg_iff.mp h)
  rw [long,sub_mul,div_mul_cancel₀ _ hp,show need f q/q.2*p.2=need f q*(p.2/q.2) by ring]
  linarith only [mul_neg_of_pos_of_neg (need_pos f q) ht]

theorem big (hd : 0 < det f p) (ht : need f p-|tr f p| ≤ t) : Large f p t := by
  unfold need at ht
  have hh := Real.sqrt_nonneg (det f p)
  have hs := Real.sq_sqrt hd.le
  have hv : 2*Real.sqrt (det f p) ≤ t := by linarith only [ht]
  exact ⟨by linarith only [hh,ht],by nlinarith only [hs,pow_le_pow_left₀ (mul_nonneg two_pos.le hh) hv 2]⟩

theorem Base.opposite (h : Base f p q) (hy : p.2*q.2 < 0) : Nodes (move f (long f p q)) p q := by
  apply h.nodes
  · apply big h.first.2
    rw [rate h.form.1]
    linarith only [stretch (f:=f) hy,neg_abs_le (tr f p)]
  apply big h.second.2
  have ht := stretch (f:=f) (p:=q) (q:=p) (by rwa [mul_comm])
  rw [show long f q p = -long f p q by unfold long; ring] at ht
  rw [rate h.form.1]
  linarith only [ht,le_abs_self (tr f q)]

def short (f : Coeff) (p q : Plane) :=
  (1-f 3)*(q.1-p.1)/(q.2-p.2)-f 4-f 5*(q.2-p.2)/(q.1-p.1)

theorem Base.aligned (h : Base f p q) :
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

theorem positive_root {r x : ℝ} (hr : 0 < r) (hx : 0 < det f p) (he : r*x = r^2+det f p) :
    Large f p x := by
  have hs : 0 < r*x := by rw [he]; exact add_pos_of_nonneg_of_pos (sq_nonneg _) hx
  exact ⟨pos_of_mul_pos_right hs hr.le,by nlinarith only [he,sq_nonneg (x-2*r)]⟩

theorem Base.forward (h : Base f p q) (hx : q.1 < p.1) :
    Nodes (move f (short f p q)) p q := by
  obtain ⟨ha,hb⟩ := h.aligned
  apply h.nodes (positive_root (sub_pos.mpr hx) h.first.2 ha)
  apply positive_root (sub_pos.mpr hx) h.second.2
  nlinarith only [hb]

theorem Base.order (h : Base f p q) (hy : 0 ≤ p.2*q.2) (hp : 0 < tr f p) (hq : tr f q < 0) :
    q.1 < p.1 := by
  rcases lt_or_gt_of_ne h.nx with hx|hx
  · exact hx
  obtain ⟨ha,hb⟩ := h.aligned
  let t := short f p q
  rw [rate h.form.1] at ha hb
  have hp' := neg_of_mul_pos_right
    (show 0 < (p.1-q.1)*(tr f p+t*p.2) by rw [ha]; exact add_pos_of_nonneg_of_pos (sq_nonneg _) h.first.2)
    (sub_nonpos.mpr hx.le)
  have hq' := pos_of_mul_pos_right
    (show 0 < (q.1-p.1)*(tr f q+t*q.2) by rw [hb]; exact add_pos_of_nonneg_of_pos (sq_nonneg _) h.second.2)
    (sub_nonneg.mpr hx.le)
  have h₁ : t*p.2 < 0 := by linarith only [hp,hp']
  have h₂ : 0 < t*q.2 := by linarith only [hq,hq']
  nlinarith only [mul_neg_of_neg_of_pos h₁ h₂,mul_nonneg (sq_nonneg t) hy]

end Chambers.Chart.Tilt
