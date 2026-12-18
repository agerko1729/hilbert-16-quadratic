import ChartLabel261

/-! An angular root on a secant between two marks forces
opposite signs of their traces. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Chart
open Chambers.Affine
variable {f g : Coeff} {a : ℝ} {p q v : Plane}

theorem charpoly (hv : v ≠ 0) (he : act (jac f p) v = a • v) :
    a*tr f p = a^2 + det f p := by
  rw [←determinant_jac,←trace_jac]
  generalize jac f p = M at *
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  simp [act] at h1 h2
  unfold trace determinant wedge
  by_cases hv' : v.1 = 0
  · have hv'' : v.2 ≠ 0 := fun h => hv (Prod.ext hv' h)
    apply mul_left_cancel₀ hv''
    linear_combination (a-M.1.1)*h2 + M.1.2*h1
  apply mul_left_cancel₀ hv'
  linear_combination (a-M.2.2)*h1 + M.2.1*h2

theorem secant (hp : p ∈ zeros f) (hq : q ∈ zeros f) :
    act (jac f p) (q-p) = -hom f (q-p) 0 ∧ act (jac f q) (q-p) = hom f (q-p) 0 := by
  have he : act (jac f p) (q-p) = vel f q-vel f p - hom f (q-p) 0 := by
    ext <;> simp [act,jac,vel,hom] <;> ring
  have he' : act (jac f q) (q-p) = vel f q-vel f p + hom f (q-p) 0 := by
    ext <;> simp [act,jac,vel,hom] <;> ring
  rw [he,he',hp,hq]; simp

theorem same_secant (hp : p ∈ marks f) (hq : q ∈ marks f) (hne : q ≠ p)
    (ht : 0 < tr f p * tr f q) : ang f (q-p) ≠ 0 := by
  intro hh
  let v := q-p
  have hv : v ≠ 0 := sub_ne_zero.mpr hne
  let a := radial f (v,0) / Affine.sq v
  have he : hom f v 0 = a • v := by
    have hn : Affine.sq v ≠ 0 := (sq_pos hv).ne'
    have hx : Affine.sq v • hom f v 0 = radial f (v,0) • v := radial_root hh
    rw [←one_smul ℝ (hom f v 0),← inv_mul_cancel₀ hn,mul_smul,hx,smul_smul]
    simp [a,div_eq_mul_inv,mul_comm]
  obtain ⟨h1,h2⟩ := secant hp.1 hq.1
  change act (jac f p) v = -hom f v 0 at h1
  change act (jac f q) v = hom f v 0 at h2
  rw [he,←neg_smul] at h1
  rw [he] at h2
  have h1 := charpoly hv h1
  have h2 := charpoly hv h2
  have ha : 0 < (-a)*tr f p := by linarith only [h1,hp.2,sq_nonneg a]
  have hb : 0 < a*tr f q := by linarith only [h2,hq.2,sq_nonneg a]
  linarith only [mul_pos ha hb,mul_nonneg (sq_nonneg a) ht.le]

theorem same_y (h : Rect f) (hp : p ∈ marks f) (hq : q ∈ marks f) (hne : q ≠ p)
    (ht : 0 < tr f p * tr f q) : q.2 ≠ p.2 := by
  intro he
  apply same_secant hp hq hne ht
  simp [ang,hom,h.2.2.1,he]

def AllSame (f : Coeff) := ∀ p ∈ marks f, ∀ q ∈ marks f, 0 < tr f p * tr f q

theorem same_of_count (hf : f ∈ U)
    (hz : (Zeros.sinks f).ncard = 0 ∨ (Zeros.sources f).ncard = 0) : AllSame f := by
  have hs := Zeros.finite (regular_of_mem hf) (simple_of_mem hf)
  rcases hz with hz|hz
  · have hn : (Zeros.sinks f).Finite := hs.subset fun _ h => h.1
    have he : Zeros.sinks f = ∅ := (ncard_eq_zero hn).mp hz
    have hh (p : Plane) (hp : p ∈ marks f) : 0 < tr f p := by
      rcases lt_or_gt_of_ne (trace_ne_zero hf p hp.1 hp.2) with ht|ht
      · have h : p ∈ Zeros.sinks f := ⟨hp.1,hp.2,ht⟩
        rw [he] at h; contradiction
      exact ht
    exact fun p hp q hq => mul_pos (hh p hp) (hh q hq)
  have hn : (Zeros.sources f).Finite := hs.subset fun _ h => h.1
  have he : Zeros.sources f = ∅ := (ncard_eq_zero hn).mp hz
  have hh (p : Plane) (hp : p ∈ marks f) : tr f p < 0 := by
    rcases lt_or_gt_of_ne (trace_ne_zero hf p hp.1 hp.2) with ht|ht
    · exact ht
    have h : p ∈ Zeros.sources f := ⟨hp.1,hp.2,ht⟩
    rw [he] at h; contradiction
  exact fun p hp q hq => mul_pos_of_neg_of_neg (hh p hp) (hh q hq)

end Chambers.Chart
