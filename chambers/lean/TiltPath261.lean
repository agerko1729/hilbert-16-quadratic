import DuetTilt261
import DuetClass261

/-! A shear ending at nodes of the prescribed stabilities stays
in the vacant locus, even if several marks are initially focal. -/
open Set
noncomputable section
namespace Chambers.Chart.Tilt
open Chambers.Affine Wheel
variable {f : Coeff} {v : ℝ}

private theorem signs {r x t : ℝ} (ht : t ∈ Icc 0 1) (hs : 0 < r*(r+x)) :
    0 < r*(r+t*x) := by
  have he := Duet.mix_pos (mul_self_pos.mpr (left_ne_zero_of_mul hs.ne')) hs ht
  nlinarith only [he]

private theorem trend {r x t : ℝ} (ht : t ∈ Ioc 0 1) (hs : 0 < r*(r+x))
    (hh : (r+t*x)^2 < (r+x)^2) : 0 < (r+t*x)*(t*x) := by
  have he := signs ⟨ht.1.le,ht.2⟩ hs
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

theorem joined (hf : f ∈ U) (hn : NoOrbit f) (hc : Form f)
    (hp : leadingTag f = 2 → ∀ p, vel f p = 0 → 0 ≤ det f p)
    (he : ∀ p, vel f p = 0 → 0 < det f p → 0 < tr f p*tr (move f v) p)
    (hnode : Nonfocal (move f v)) : JoinedIn U f (move f v) := by
  have hF : Continuous (fun t : ℝ => move f (t*v)) := (cont f).comp (continuous_id.mul continuous_const)
  apply JoinedIn.ofLine hF.continuousOn (by simp [stationary]) (by simp)
  rintro _ ⟨t,ht,rfl⟩
  rcases ht.1.eq_or_lt with h₀|h₀
  · simpa [←h₀,stationary] using hf
  apply regular hf hn hc hp
  · intro p hu hd
    have hi := he _ hu hd
    rw [rate hc.1] at hi ⊢
    rw [mul_assoc t v]
    exact signs ht hi
  intro p hv hd
  have hi := he _ hv (by rw [←index f (t*v)]; exact focus_index hd)
  have hq := hnode p ((fixed f v).symm.subset hv)
  rw [Node.Focus,trace_jac,determinant_jac,index] at hd
  rw [index] at hq
  have hr := hd.trans_le hq
  rw [rate hc.1,rate hc.1,mul_assoc] at hr
  rw [rate hc.1] at hi
  have hb := trend ⟨h₀,ht.2⟩ hi hr
  rw [handed,hand (form hc _).1,rate hc.1]
  nlinarith only [hb]

theorem noSad {p q : Plane} (hf : f ∈ U) (h : Duet.Pair f p q) (ht : leadingTag f = 2) :
    ∀ z, vel f z = 0 → 0 ≤ det f z := by
  have hu := (Zeros.profile_index hf).2
  rw [h.sources,h.sinks,ht,ncard_singleton,ncard_singleton] at hu
  have hz : (Zeros.saddles f).ncard = 0 := by omega
  have hs := Zeros.finite (regular_of_mem hf) (simple_of_mem hf)
  have he : Zeros.saddles f = ∅ := (ncard_eq_zero (hs.subset fun _ h' => h'.1)).mp hz
  intro z hv
  by_contra! hd
  have hh : z ∈ Zeros.saddles f := ⟨hv,hd⟩
  simp [he] at hh

theorem paired {p q : Plane} (hf : f ∈ U) (hn : NoOrbit f) (hc : Form f)
    (h : Duet.Pair f p q) (hg : Duet.Pair (move f v) p q)
    (hm : Nonfocal (move f v)) : JoinedIn U f (move f v) := by
  apply joined hf hn hc (noSad hf h) _ hm
  intro r hr hd
  rcases h.positive hr hd.le with rfl|rfl
  · exact mul_pos h.source.2.2 hg.source.2.2
  exact mul_pos_of_neg_of_neg h.sink.2.2 hg.sink.2.2

end Chambers.Chart.Tilt
