import AscendFullZeros261
import AscendFullReach261

/-! A mixed saddle circuit is the only possible obstruction in
the larger chart with three distinct strong returns. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles Saddle Restoration Confinement One.Stable
open Bautin (model)
variable {p : Params} {b : Positive.Profile} {m : Plane} {G : Orbit}

theorem Stack.larger_mark (t : Stack p m) (w : LargerSide p) : p.A<m.2 := by
  have ht := (t.larger_source w).1
  rw [Params.mark_trace w.hp t.low.pos t.low.zero,Params.h,div_pos_iff_of_pos_right t.low.pos] at ht
  exact sub_pos.mp (pos_of_mul_pos_left ht (by linarith [t.low.pos]))

namespace Stack
variable (t : Stack p m) (w : LargerSide p) (hb : 0≤p.β)
include t w hb

theorem full_short (h : FullBox p b) : Short p := by
  obtain ⟨G,P,r,hg,hs,hr,hd⟩ := middle t.mid (t.larger_slopes w hb).2.1.le
  exact fun _ hy => h.projection hg hr hd t.low.zero (t.larger_mark w).le hs hy

theorem full_upper (hg : p.field.PeriodicOrbit G) (hs : Surrounds G m) : p.field.hyperbolic G := by
  obtain ⟨u,_,hu,he⟩ := launches hg hs
  have hr := disk_return hg hs t.low.zero (horiz p) hu (he true) _ ⟨hu,le_rfl⟩
  have hv := periodic_fixed hg hs t.low.zero (horiz p) hu (he true)
  have hne : deriv (Confinement.delta p.field m) (u true)≠0 := by
    obtain ⟨h₁,h₂,h₃⟩ := t.larger_slopes w hb
    rcases t.all ⟨hr,sub_eq_zero.mpr hv⟩ with h|h|h
    · rw [h]; exact h₁.ne
    · rw [h]; exact h₂.ne'
    rw [h]; exact h₃.ne
  rw [delta_eq hr t.low.zero,sub_ne_zero] at hne
  obtain ⟨Γ,hΓ,hP⟩ := hr.orbit t.low.zero hv
  have hmem : launch m (u true)∈Γ∩markRay m := hΓ.symm ▸ mem_singleton _
  rw [hg.eq_of_mem hP.periodic (he true) hmem.1]
  exact ⟨_,_,hP,hne⟩

theorem full_regular (hc : ¬circuit (model p)) : model p∈U := by
  obtain ⟨b,h⟩ := t.full_box w hb
  have ha := t.larger_mark w
  have hh := t.full_short w hb h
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
    exact t.full_upper w hb hp (e ▸ hs)
  exact hc he

end Stack
end Chambers.Ascend
