import AscendDuetBanks261

/-! No extra regularity assumptions are needed on the
    two-return side of a sink with an opposite orbit. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles Confinement One.Stable
open Bautin (model)
open Fence.Port (Pair)
variable {p : Params} {m a : Plane} {t : ℝ} {b : Positive.Profile} {G : Orbit}

theorem Cold.back (h : Cold p b) (hg : p.field.PeriodicOrbit G)
    (he : p.field.eval m=0) (hy : m.2<0) (hs : Surrounds G m) : p.field.hyperbolic G := by
  have ha := h.pos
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


theorem Banks.shift (h : Banks p b m) (ht : p.field.trace m<0) : b.d<0 := by
  apply lt_of_le_of_ne h.cold.shift
  intro e
  have he : p.R p.A=0 := by rw [(Fence.Two.levels h.cold.repr).1,e,mul_zero,zero_mul]
  have hg := h.toWell.unique_R h.region.pos he
  rw [Params.mark_trace h.region.hp h.upper h.zero,Params.h,←hg,sub_self,zero_mul,zero_div] at ht
  exact ht.false

theorem Banks.simple (h : Banks p b m) (ht : p.field.trace m<0) (v : Pair p m) (hr : Cross p m t) :
    deriv (D p m) t≠0 := by
  rw [D,delta_eq hr.ray hr.zero,sub_ne_zero]
  rcases lt_or_ge t v.hi with hi|hi
  · exact (ChamberInputs.DriveTest.simple_pair h.cold.repr (h.shift ht) hr v.right hi).1
  exact (ChamberInputs.DriveTest.simple_pair h.cold.repr (h.shift ht) v.left hr (v.lt.trans_le hi)).2

theorem Banks.front (h : Banks p b m) (ht : p.field.trace m<0) (v : Pair p m)
    (hg : p.field.PeriodicOrbit G) (hs : Surrounds G m) : p.field.hyperbolic G := by
  obtain ⟨u,_,hu,he⟩ := launches hg hs
  have hr := disk_return hg hs h.zero (horiz p) hu (he true) _ ⟨hu,le_rfl⟩
  have hv := periodic_fixed hg hs h.zero (horiz p) hu (he true)
  have hne := h.simple ht v ⟨h.zero,h.upper,hr,hv⟩
  rw [D,delta_eq hr h.zero,sub_ne_zero] at hne
  obtain ⟨Γ,hΓ,hP⟩ := hr.orbit h.zero hv
  have hmem : launch m (u true)∈Γ∩markRay m := hΓ.symm ▸ mem_singleton _
  rw [hg.eq_of_mem hP.periodic (he true) hmem.1]
  exact ⟨_,_,hP,hne⟩

theorem Banks.finite (h : Banks p b m) (ht : p.field.trace m<0) : ¬badFinite (model p) := by
  rintro ⟨x,hx,hd|⟨_,hd⟩⟩
  · exact (h.pure x hx).ne' hd
  rw [←Ascend.trace] at hd
  rw [←evalu] at hx
  rcases lt_or_gt_of_ne (axis_zero h.region hx).1 with hz|hz
  · exact (h.lower hx hz).2.2.ne hd
  exact ht.ne (h.unique x hz hx ▸ hd)

theorem Banks.valid (h : Banks p b m) (ht : p.field.trace m<0) (v : Pair p m) (hc : Carry p) : model p∈U := by
  apply (regular_iff _).mpr
  rintro (he|he|he|he)
  · exact h.finite ht he
  · exact h.region.infinity he
  · apply Capture.nonneutral_of_hyperbolic _ he
    simp only [model_field]
    intro G hp
    have hz : ∃ z, p.field.eval z=0 ∧ Surrounds G z := by
      obtain ⟨z,hz,hu,⟨T,hT,hp⟩,rfl⟩ := hp
      exact (show Loop p.field from ⟨z,hz,hu,T,hT,hp⟩).encloses
    obtain ⟨z,hz,hs⟩ := hz
    rcases lt_or_gt_of_ne (axis_zero h.region hz).1 with hx|hx
    · exact h.cold.back hp hz hx hs
    exact h.front ht v hp (h.unique z hx hz ▸ hs)
  exact h.safe hc he

theorem Banks.unfenced (h : Banks p b m) (hc : Carry p) : ¬Nonempty (Bautin.Sky.Fence p.flipped) := by
  obtain ⟨z,hm,hy⟩ := hc
  have he := ((FourCycles.disk_marks _).subset_good hm).1
  exact (h.lower_well he hy).no_fence (h.region.pure_back h.pure) (h.cold.back_descends hm hy)

end Chambers.Ascend.Duets
