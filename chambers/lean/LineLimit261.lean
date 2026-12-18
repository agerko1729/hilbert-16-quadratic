import EquatorLimit261
import Oscillation261

/-! A limit set contained in a great semicircle reduces to a point.
Crossings of a plane transverse to that semicircle would have to
occur in both directions at the very same point. -/
open Filter Set Function
open scoped Topology
noncomputable section
namespace Chambers.Limit
open Chambers.Oscillation (test)

def along (v : Plane) (z : Space) : ℝ := v.1*z.1.1 + v.2*z.1.2
def cut (v : Plane) (p : Space) (z : Space) : ℝ := p.2 * along v z - along v p * z.2

variable {f : Coeff} {z : ℝ → Space} {p q : Space} {v : Plane} {c : ℝ}

theorem test_deriv (hz : Solution f z) (v : Plane) (c t : ℝ) :
    HasDerivAt (test v c ∘ z) (test v c (compact f (z t))) t := by
  have h := hz.ode t
  exact (((Lyap.Yrate h).const_mul v.1).sub ((Lyap.Xrate h).const_mul v.2)).sub
    ((Lyap.Wrate h).const_mul c)

theorem cut_deriv (hz : Solution f z) (v : Plane) (p : Space) (t : ℝ) :
    HasDerivAt (cut v p ∘ z) (cut v p (compact f (z t))) t := by
  have h := hz.ode t
  have h' := ((Lyap.Xrate h).const_mul v.1).add ((Lyap.Yrate h).const_mul v.2)
  exact (h'.const_mul p.2).sub ((Lyap.Wrate h).const_mul (along v p))

theorem cut_self (v : Plane) (p : Space) : cut v p p = 0 := by unfold cut; ring

theorem positive_v (hv : v ≠ 0) : 0 < v.1^2 + v.2^2 := by
  have hn : (v,(0:ℝ)) ≠ 0 := fun e => hv (congrArg Prod.fst e)
  simpa [dot,pow_two] using Lyap.dot_pos hn

theorem outer (hv : v ≠ 0) (hq : q ∈ disk) (hw : q.2 = 0) (he : test v c q = 0) :
    q ∈ pair v := by
  refine ⟨hq,along v q / (v.1^2 + v.2^2),Prod.ext ?_ hw⟩
  unfold test at he
  rw [hw,mul_zero,sub_zero] at he
  have h := (positive_v hv).ne'
  apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,along]
  · field_simp
    linear_combination - v.2 * he
  · field_simp
    linear_combination v.1 * he

theorem ray (hv : v ≠ 0) (hw : 0 < p.2) (hp : test v c p = 0)
    (hq : test v c q = 0) (he : cut v p q = 0) : q = (q.2 / p.2) • p := by
  have hn := (positive_v hv).ne'
  unfold cut along at he
  unfold test at hp hq
  apply Prod.ext
  · apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    · field_simp
      apply mul_left_cancel₀ hn
      linear_combination v.1 * he - v.2 * (p.2 * hq - q.2 * hp)
    · field_simp
      apply mul_left_cancel₀ hn
      linear_combination v.2 * he + v.1 * (p.2 * hq - q.2 * hp)
  · exact (div_mul_cancel₀ _ hw.ne').symm

theorem on_ray (hp : p ∈ disk) (hq : q ∈ disk) {k : ℝ} (hk : 0 ≤ k)
    (he : q = k • p) : q = p := by
  have hh := Return.unit_dot hq
  rw [he,Lyap.dot_scale,Return.unit_dot hp,mul_one] at hh
  have : k = 1 := by nlinarith
  simpa [this] using he

theorem levels {g : ℝ → ℝ} {r : ℝ} (h : HasDerivAt g r 0) (hn : r ≠ 0) (he : g 0 = 0) :
    (∃ t, g t < 0) ∧ ∃ t, 0 < g t := by
  constructor
  · by_contra! hh
    have hmin : IsLocalMin g 0 := Eventually.of_forall fun t => he.le.trans (hh t)
    exact hn (hmin.hasDerivAt_eq_zero h)
  · by_contra! hh
    have hmax : IsLocalMax g 0 := Eventually.of_forall fun t => (hh t).trans he.ge
    exact hn (hmax.hasDerivAt_eq_zero h)

theorem line_end (hz : Solution f z) (hfin : (fixed f).Finite) (hv : v ≠ 0)
    (he : ∀ p ∈ omega z, test v c p = 0) :
    (omega z).Subsingleton := by
  apply finite_collapse hz
  apply (hfin.union (finite_pair v)).subset
  intro p hp
  have hd := in_disk hz hp
  rcases hd.2.eq_or_lt with hb|hw
  · exact .inr (outer hv hd hb.symm (he _ hp))
  left
  refine ⟨hd,?_⟩
  obtain ⟨x,hx,hx₀,hx'⟩ := travels hz hp
  have h₁ : test v c (compact f p) = 0 := by
    have ht := test_deriv hx v c 0
    have ht' : test v c ∘ x = fun _ => 0 := funext fun t => he _ (hx' t)
    rw [ht',hx₀] at ht
    exact ht.unique (hasDerivAt_const _ _)
  have hun (q) (hq : q ∈ omega z) (hc : cut v p q = 0) : q = p :=
    on_ray hd (in_disk hz hq) (div_nonneg (in_disk hz hq).2 hw.le)
      (ray hv hw (he _ hp) (he _ hq) hc)
  have h₂ : cut v p (compact f p) = 0 := by
    by_contra hn
    have ht := cut_deriv hx v p 0
    rw [hx₀] at ht
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := levels ht hn (by simp [hx₀,cut_self])
    have hc : Continuous (cut v p) := by unfold cut along; fun_prop
    have hd' : Continuous (compact f) := by unfold compact radial hom; fun_prop
    obtain ⟨q,hq,hu,hdq⟩ := both hz (hx' a) (hx' b) hc (hc.comp hd')
      (cut_deriv hz v p) ha hb (fun a ha b hb ea eb => (hun a ha ea).trans (hun b hb eb).symm)
    exact hn ((hun _ hq hu) ▸ hdq)
  have hr := ray hv hw (he _ hp) h₁ h₂
  let k := (compact f p).2 / p.2
  change compact f p = k • p at hr
  have ht := tangent_compact f p hd
  have hd' : dot p (k • p) = k := by
    have he' := Lyap.dot_scale 1 k p p
    simpa [Return.unit_dot hd] using he'
  rw [hr,hd'] at ht
  simpa [ht] using hr

end Chambers.Limit
