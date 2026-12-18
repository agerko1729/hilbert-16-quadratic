import BendExtent261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Flank.Well
open Chambers.Affine Wheel
variable {v : Well} {t z : ℝ} {K : Set Plane}
private theorem h₁ : (1:ℝ)^2=1 := by norm_num

def origin (v : Well) (t : ℝ) := (v.twin t).turn (v.shiftTime t)

theorem Base.light (h : v.Base) (u : Plane) :
    v.light t v.c u=v.sideGap*v.step*(u.1+(1-(v.twin t).ρ)-(v.twin t).μ*u.2) := by
  have he := h.step.ne'
  have hf := h.sideGap.ne'
  rcases (unit_iff _).mp h.unit with hg|hg <;>
    simp [Well.light,beam,act,axes,M,pole,twin,hg] <;>field_simp <;>unfold Well.sideGap <;>ring

theorem Base.glow (h : v.Base) (he : t^2<v.width)
    (hg : Guard (v.origin t) K) (hr : RegularRim (v.origin t) K) :
    ∀ᶠ z in 𝓝 v.c,∀ u∈closure (Wheel.inner K),0<v.light t z u := by
  apply hg.compact_inner.eventually_forall_of_forall_eventually
  intro u hu
  have hl : 0<v.light t v.c u := by
    let R := h.twin_rail he
    let r := (v.twin t).rail R.good R.skew h₁ (v.shiftTime t-(v.twin t).β)
    have hh : 0<r.L u := by
      by_cases hz : u=0
      · simpa [Rail.L,Rail.S,hz] using r.width
      exact r.moving_pos hg (fun _ hp hv => (hr _ hp hv).elim) hu (spin_move (hr.strict hg hu hz))
    simp only [Rail.L,Rail.S,r,Twin.Pair.rail,one_mul] at hh
    rw [h.light]
    exact mul_pos (mul_pos h.sideGap h.step) hh
  have hv : Continuous (fun p : ℝ × Plane => v.light t p.1 p.2) := by
    unfold Well.light beam act;fun_prop
  exact hv.continuousAt.eventually_const_lt hl

structure Bend (v : Well) (t z : ℝ) (K : Set Plane) : Prop where
  base : v.Base
  gap : t^2<v.width
  edge : v.NearEdge t z
  guard : Guard (v.origin t) K
  regular : RegularRim (v.origin t) K
  glow : ∀u∈closure (Wheel.inner K),0<v.light t z u

theorem Full.bend (h : v.Full t) (he : v.p≠1) (w : v.Fork t) :
    ∃ z K, Bend v t z K ∧ v.p*(w.l-1)<1 := by
  have ho : occupied (v.F t) v.M := occupied_iff.mpr (by rw [h.2.2.2.2];norm_num)
  have hh := w.bound h.1 he ho
  have ha : Tests.At (v.F t) v.M := ⟨(occupied_focus ho).1,Binest.det_pos ho,Binest.occ_present ho⟩
  obtain ⟨x,K,hK⟩ := h.1.seen h.2.1 (w.positive h.1) ha
  have hr := RegularRim.of_orbit hK.periodic
  obtain ⟨z,hz,hb⟩ := ((w.near h.1 hh).and ((h.1.glow h.2.1 hK.guard hr).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨z,K,⟨h.1,h.2.1,hz,hK.guard,hr,hb⟩,hh⟩

end Chambers.Flank.Well