import SweepCompare261
import TiltPath261
import ChartOrder261

/-! Three-direction trace deformations through multiple foci.
Each mark may have its own nodal target beyond the endpoint. -/
open Set
noncomputable section
namespace Chambers.Chart.Tilt
open Chambers.Affine Wheel
variable {f : Coeff} {v t : ℝ}

theorem sweep (hf : f ∈ U) (hn : NoOrbit f) (hc : Form f)
    (he : ∀ p, vel f p = 0 → 0 < det f p → 0 < tr f p*tr (move f t) p)
    (hs : ∀ p, vel f p = 0 → Node.Focus (jac (move f t) p) → 0 < handed (move f t) p*t) :
    move f t ∈ U := by
  let g := move f t
  have hg := form hc t
  have hk := fixed f t
  have ha : ¬badFinite g := by
    rintro ⟨p,hp,hd|⟨hd,ht⟩⟩
    · rw [index] at hd; exact simple_of_mem hf p (hk.subset hp) hd
    rw [index] at hd
    exact right_ne_zero_of_mul (he p (hk.subset hp) hd).ne' ht
  have h : Compare f g := by
    refine ⟨hf,hn,hk,ha,hg.infty.1,?_⟩
    intro p hp hd
    have hd' : 0 < det f p := by rw [←index f t]; exact focus_index hd
    refine ⟨hd',he p (hk.subset hp) hd',?_⟩
    intro q
    unfold vel
    rw [sign,←mul_assoc]
    exact mul_nonneg (hs p (hk.subset hp) hd).le (sq_nonneg _)
  have hl : leadingTag g = leadingTag f := Node.left_tag (by rw [unit]; norm_num) _
  rcases hc.tags with ⟨_,_,_,ht⟩|⟨ht,hu,hv⟩
  · exact h.mem (by rw [hl,ht]; norm_num)
  have h₀ : 1 < g 3 := by unfold g; rw [spec hc.1]; exact ht
  have h₁ : g 9 = 0 := hg.1.2.2.1
  have h₂ : g 10 = 1 := hg.1.2.2.2.1
  apply h.sweep hg.infty.2 (by simp [ang,hom,h₁]) _ (separated hc.1 ht hu)
    (fun p hp hd => strict hc.1 hu.ne (hs _ (hk.subset hp) hd))
  simp [Chambers.turn,radial,hom,h₂]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₀.le) (zero_lt_one.trans h₀).le

private theorem preserve {r x t : ℝ} (ht : t ∈ Icc 0 1) (hs : 0 < r*(r+x)) :
    0 < r*(r+t*x) := by
  have he := Duet.mix_pos (mul_self_pos.mpr (left_ne_zero_of_mul hs.ne')) hs ht
  nlinarith only [he]

private theorem increase {r x t : ℝ} (ht : t ∈ Ioc 0 1) (hs : 0 < r*(r+x))
    (hh : (r+t*x)^2 < (r+x)^2) : 0 < (r+t*x)*(t*x) := by
  have he := preserve ⟨ht.1.le,ht.2⟩ hs
  have hn : 0 < (r+t*x)*(r+x) := Node.Pair.Patch.sign_cross he hs
  rcases mul_pos_iff.mp hn with h|h
  · have hx : 0 < x := by
      by_contra! hx
      have hz : r+x ≤ r+t*x := by linarith only [mul_le_mul_of_nonpos_right ht.2 hx]
      exact hh.not_ge (pow_le_pow_left₀ h.2.le hz 2)
    exact mul_pos h.1 (mul_pos ht.1 hx)
  have hx : x < 0 := by
    by_contra! hx
    have hz : -(r+x) ≤ -(r+t*x) := by linarith only [mul_le_mul_of_nonneg_right ht.2 hx]
    have hb := pow_le_pow_left₀ (neg_nonneg.mpr h.2.le) hz 2
    rw [neg_sq,neg_sq] at hb
    exact hh.not_ge hb
  exact mul_pos_of_neg_of_neg h.1 (mul_neg_of_pos_of_neg ht.1 hx)

def Target (f : Coeff) (v : ℝ) (p : Plane) :=
  ∃ r ≥ (1:ℝ), 0 < tr f p*tr (move f (r*v)) p ∧ 4*det f p ≤ tr (move f (r*v)) p ^ 2

theorem Target.between {p : Plane} (h : Target f v p) (hc : Form f) (ht : t ∈ Ioc 0 1) :
    0 < tr f p*tr (move f (t*v)) p ∧
    (Node.Focus (jac (move f (t*v)) p) → 0 < handed (move f (t*v)) p*(t*v)) := by
  obtain ⟨r,hr,hs,hq⟩ := h
  have hr' := zero_lt_one.trans_le hr
  have hu : t/r ∈ Ioc 0 1 := ⟨div_pos ht.1 hr',(div_le_one hr').mpr (ht.2.trans hr)⟩
  have he : t*v*p.2 = t/r*(r*v*p.2) := by field_simp
  rw [rate hc.1] at hs hq
  refine ⟨?_,fun hd => ?_⟩
  · rw [rate hc.1,he]
    exact preserve ⟨hu.1.le,hu.2⟩ hs
  rw [Node.Focus,trace_jac,determinant_jac,index,rate hc.1,he] at hd
  have hb := increase hu hs (hd.trans_le hq)
  rw [←he] at hb
  rw [handed,hand (form hc _).1,rate hc.1]
  nlinarith only [hb]

theorem targeted (hf : f ∈ U) (hn : NoOrbit f) (hc : Form f)
    (he : ∀ p ∈ marks f, Target f v p) : JoinedIn U f (move f v) := by
  have hF : Continuous (fun t : ℝ => move f (t*v)) := (cont f).comp (continuous_id.mul continuous_const)
  apply JoinedIn.ofLine hF.continuousOn (by simp [stationary]) (by simp)
  rintro _ ⟨t,ht,rfl⟩
  rcases ht.1.eq_or_lt with h₀|h₀
  · simpa [←h₀,stationary] using hf
  apply sweep hf hn hc
  · intro p hp hd; exact ((he p ⟨hp,hd⟩).between hc ⟨h₀,ht.2⟩).1
  intro p hp hd
  exact ((he p ⟨hp,by rw [←index f (t*v)]; exact focus_index hd⟩).between hc ⟨h₀,ht.2⟩).2 hd

end Chambers.Chart.Tilt