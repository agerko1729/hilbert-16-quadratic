import AscendZeros261
import AscendStack261
import ClosedEvents261
import TestChange261

/-! In the one-direction chart three distinct returns around a strong
mark suffice for membership in the actual discriminant complement. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles Confinement One.Stable
open Bautin (model)
variable {p : Params} {m : Plane} {G : Orbit} {b : Positive.Profile}

theorem Box.back (h : Box p b) (hg : p.field.PeriodicOrbit G)
    (he : p.field.eval m=0) (hy : m.2<0) (hs : Surrounds G m) : p.field.hyperbolic G := by
  have ha := h.basic.1
  let u := p.flipConjugacy ha.ne'
  have hu : ContDiff ℝ 3 u.map := by change ContDiff ℝ 3 p.flipPoint; unfold Params.flipPoint;fun_prop
  have hpos : 0<(u.map m).2 := by
    change 0<(p.flipPoint m).2
    simp only [Params.flipPoint]
    exact div_pos (neg_pos.mpr hy) ha
  have ht := upper_orbit (u.periodic hg) (Conjugacy.surrounds_map u.map hs) (u.equilibrium he) hpos
  obtain ⟨s⟩ := Retention.section_exists hg
  let t := s.return_at hg
  obtain ⟨Q,hQ,hm⟩ := u.returnAt t hu
  have hq := h.strict ht hQ
  refine ⟨_,_,t,?_⟩
  intro h₁
  rcases hm with ⟨_,rfl⟩|⟨_,he⟩
  · exact hq.ne h₁
  rw [h₁,one_mul] at he
  exact hq.ne he

theorem middle {x : ℝ} (v : Cross p m x) (ht : 0≤deriv (Confinement.delta p.field m) x) :
    ∃ G P r, G⊆upperHalfPlane ∧ Surrounds G m ∧ ReturnAt p.field G P r ∧ 1≤deriv P r := by
  obtain ⟨G,hg,hr⟩ := v.ray.orbit v.zero v.fix
  have he : launch m x∈G∩markRay m := hg.symm ▸ mem_singleton _
  have hv := periodic_inside hr.periodic (enclosed_good v.surrounds v.zero) (horiz p) he.1
  have hu := upper_orbit hr.periodic hv v.zero v.pos
  rw [delta_eq v.ray v.zero] at ht
  exact ⟨G,_,x,hu,hv,hr,sub_nonneg.mp ht⟩

namespace Stack
variable (t : Stack p m) (w : OneSide p)
include t w

theorem short (h : Box p b) : Short p := by
  obtain ⟨G,P,r,hg,hs,hr,hd⟩ := middle t.mid (t.slopes w).2.1.le
  exact fun _ hy => h.projection hg hr hd t.low.zero (t.profile w).1.le hs hy

theorem upper (hg : p.field.PeriodicOrbit G) (hs : Surrounds G m) : p.field.hyperbolic G := by
  obtain ⟨u,_,hu,he⟩ := launches hg hs
  have hr := disk_return hg hs t.low.zero (horiz p) hu (he true) _ ⟨hu,le_rfl⟩
  have hv := periodic_fixed hg hs t.low.zero (horiz p) hu (he true)
  have hne : deriv (Confinement.delta p.field m) (u true)≠0 := by
    obtain ⟨h₁,h₂,h₃⟩ := t.slopes w
    rcases t.all ⟨hr,sub_eq_zero.mpr hv⟩ with h|h|h
    · rw [h]; exact h₁.ne
    · rw [h]; exact h₂.ne'
    rw [h]; exact h₃.ne
  rw [delta_eq hr t.low.zero,sub_ne_zero] at hne
  obtain ⟨Γ,hΓ,hP⟩ := hr.orbit t.low.zero hv
  have hmem : launch m (u true)∈Γ∩markRay m := hΓ.symm ▸ mem_singleton _
  rw [hg.eq_of_mem hP.periodic (he true) hmem.1]
  exact ⟨_,_,hP,hne⟩

theorem regular : model p∈U := by
  obtain ⟨ha,_,_,b,h,_⟩ := t.profile w
  have hh := t.short w h
  apply (regular_iff _).mpr
  rintro (he|he|he|he)
  · exact h.finite w hh t.low.zero ha.le t.strong he
  · exact w.infinity he
  · apply Capture.nonneutral_of_hyperbolic _ he
    simp only [model_field]
    intro G hp
    have hz : ∃ z, p.field.eval z=0 ∧ Surrounds G z := by
      obtain ⟨z,hz,hu,⟨T,hT,hp⟩,rfl⟩ := hp
      exact (show Loop p.field from ⟨z,hz,hu,T,hT,hp⟩).encloses
    obtain ⟨z,hz,hs⟩ := hz
    rcases h.split_zero w hh t.low.zero ha.le hz with hx|e
    · exact h.back hp hz hx hs
    exact t.upper w hp (e ▸ hs)
  exact w.no_chain (h.pure w hh) he

end Stack
end Chambers.Ascend
