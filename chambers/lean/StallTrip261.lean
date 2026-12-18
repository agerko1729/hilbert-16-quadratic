import StallEnergy261

/-! Matched turn energies force equal forces at an interior
height. The argument is independent of elapsed time. -/
open Function Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Wheel.Energy

structure Trip (F : ℝ → ℝ) (a : ℝ) where
  up : ℝ → ℝ
  down : ℝ → ℝ
  pos : Leg F up 1 a
  neg : Leg F down (-1) a
  cont : ContinuousOn F (Ioo 0 a)

namespace Trip
variable {F J : ℝ → ℝ} {a b : ℝ} (s : Trip F a) (t : Trip J b)

def loss (x : ℝ) := E s.up x-E s.down x

theorem ends : s.loss a=0 := by simp [loss,E,s.pos.stop,s.neg.stop]
theorem continuous : ContinuousOn s.loss (Icc 0 a) := s.pos.contE.sub s.neg.contE
theorem deriv {x : ℝ} (hx : x∈Ioo 0 a) : HasDerivAt s.loss (s.up x+s.down x) x := by
  convert! (s.pos.rate x hx).fun_sub (s.neg.rate x hx) using 1
  ring
theorem mono : MonotoneOn s.loss (Icc 0 a) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) s.continuous
  · rw [interior_Icc];exact fun x hx => (s.deriv hx).differentiableAt.differentiableWithinAt
  rw [interior_Icc];intro x hx
  rw [(s.deriv hx).deriv]
  exact add_nonneg (s.pos.sign _ (Ioo_subset_Icc_self hx)) (s.neg.sign _ (Ioo_subset_Icc_self hx))

theorem excludes (h₁ : s.up 0=t.up 0) (h₂ : s.down 0=t.down 0)
    (hg : ∀ x∈Ioo 0 (min a b), J x < F x) : False := by
  have hu (x) (hx : x∈Ioo 0 (min a b)) := s.pos.smaller t.pos h₁ hg hx
  have hd (x) (hx : x∈Ioo 0 (min a b)) := s.neg.smaller t.neg h₂ hg hx
  have ha := s.pos.positive
  have hb := t.pos.positive
  rcases le_total a b with h|h
  · have hm : StrictMonoOn (fun x => t.loss x-s.loss x) (Icc 0 a) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        ((t.continuous.mono (Icc_subset_Icc_right h)).sub s.continuous)
      rw [interior_Icc];intro x hx
      have hy := Ioo_subset_Ioo_right h hx
      have he : x∈Ioo 0 (min a b) := by rwa [min_eq_left h]
      exact (((t.deriv hy).fun_sub (s.deriv hx)).deriv.symm ▸ sub_pos.mpr (add_lt_add (hu x he) (hd x he)))
    have hh := hm (left_mem_Icc.mpr ha.le) (right_mem_Icc.mpr ha.le) ha
    have he := t.mono ⟨ha.le,h⟩ (right_mem_Icc.mpr hb.le) h
    have hy : s.loss 0=t.loss 0 := by simp [loss,E,h₁,h₂]
    change t.loss 0-s.loss 0<t.loss a-s.loss a at hh
    linarith [t.ends,s.ends]
  have hm : StrictMonoOn (fun x => E t.up x-E s.up x) (Icc 0 b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (t.pos.contE.sub (s.pos.contE.mono (Icc_subset_Icc_right h)))
    rw [interior_Icc];intro x hx
    have hy := Ioo_subset_Ioo_right h hx
    have he : x∈Ioo 0 (min a b) := by rwa [min_eq_right h]
    have hv := ((t.pos.rate x hx).fun_sub (s.pos.rate x hy)).deriv
    change 0<_root_.deriv (fun x => E t.up x - E s.up x) x
    rw [hv]
    linarith [hu x he,hg x he]
  have hh := hm (left_mem_Icc.mpr hb.le) (right_mem_Icc.mpr hb.le) hb
  dsimp [E] at hh
  rw [h₁,t.pos.stop] at hh
  nlinarith only [hh,sq_nonneg (s.up b)]

theorem matched (h₁ : s.up 0=t.up 0) (h₂ : s.down 0=t.down 0) :
    ∃ x∈Ioo 0 (min a b), F x=J x := by
  let I := Ioo 0 (min a b)
  have hc : ContinuousOn (fun x => F x-J x) I :=
    (s.cont.mono (Ioo_subset_Ioo_right (min_le_left _ _))).sub
      (t.cont.mono (Ioo_subset_Ioo_right (min_le_right _ _)))
  have hx : ∃ x∈I, F x ≤ J x := by
    by_contra! hn
    exact s.excludes t h₁ h₂ hn
  have hy : ∃ y∈I, J y ≤ F y := by
    by_contra! hn
    apply t.excludes s h₁.symm h₂.symm
    rwa [min_comm]
  obtain ⟨x,hx,h⟩ := hx
  obtain ⟨y,hy,hh⟩ := hy
  obtain ⟨t,ht,he⟩ := isPreconnected_Ioo.intermediate_value hx hy hc
    ⟨sub_nonpos.mpr h,sub_nonneg.mpr hh⟩
  exact ⟨t,ht,sub_eq_zero.mp he⟩

end Trip
end Chambers.Wheel.Energy
