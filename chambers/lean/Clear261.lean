import Eigen261

/-! The one-way line prevents a marked closed orbit and cuts every
finite recurrent network. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Collar
open Chambers.Affine

def Permitted (f : Coeff) (p : Plane) : Prop :=
  4*det f p < tr f p^2 ∨ ∃ v, Strong f p v

def Clear (f : Coeff) : Prop := ∀ p, vel f p = 0 →
  det f p < 0 ∨ (0 < det f p ∧ tr f p ≠ 0 ∧ Permitted f p)

variable {f : Coeff} {p v : Plane}

theorem meet {S : Set Plane} (he : FourCycles.Surrounds S p) (hn : v ≠ 0) :
    ∃ q ∈ S, wedge v (q-p) = 0 := by
  by_contra! h
  let line := fun t : ℝ => p+t • v
  have hc : Continuous line := by unfold line; fun_prop
  have hs : line '' univ ⊆ connectedComponentIn Sᶜ p := by
    apply (isPreconnected_univ.image _ hc.continuousOn).subset_connectedComponentIn
      ⟨0,mem_univ _,by simp [line]⟩
    rintro _ ⟨t,_,rfl⟩ hh
    apply h _ hh
    simp [line,wedge]; ring
  let L := fun q => dot v (q-p) / Affine.sq v
  have hl : Continuous L := by unfold L dot; fun_prop
  have hw (t : ℝ) : L (line t) = t := by
    unfold L line
    rw [add_sub_cancel_left]
    apply (div_eq_iff (sq_pos hn).ne').mpr
    simp [dot,Affine.sq]; ring
  obtain ⟨m,hm⟩ := (he.2.isCompact_closure.image hl).bddAbove
  have hb := hm (mem_image_of_mem L (subset_closure (hs ⟨m+1,mem_univ _,rfl⟩)))
  rw [hw] at hb
  linarith only [hb]

theorem Strong.excludes {z : ℝ → Space} {T : ℝ}
    (h : Strong f p v) (e : ClosedOrbit f z T) (hv : vel f p = 0) (hd : 0 < det f p)
    (he : FourCycles.Surrounds (range (affine ∘ z)) p) : False := by
  obtain ⟨_,⟨s,rfl⟩,hs⟩ := meet he h.nonzero
  let L := fun t => wedge v (affine (z t)-p)
  have hrs (t : ℝ) : HasDerivAt L ((z t).2*wedge v (vel f (affine (z t)))) t := by
    have hr := (e.toTrajectory.affine_rate (e.interior t).ne').sub_const p
    have hx := hr.hasFDerivAt.fst.hasDerivAt
    have hy := hr.hasFDerivAt.snd.hasDerivAt
    exact ((hy.const_mul v.1).sub (hx.const_mul v.2)).congr_deriv (by simp [wedge]; ring)
  have hup (t : ℝ) (hz : L t = 0) : 0 < deriv L t := by
    rw [(hrs t).deriv]
    exact mul_pos (e.interior t) (h.cross hv hd (e.outer hv hd t) hz)
  have he' := FourCycles.Excursion.upcross (show s < s+T from lt_add_of_pos_right s e.pos)
    (fun t _ => (hrs t).differentiableAt) (fun t _ => hup t) hs.ge
  unfold L at he'
  rw [e.periodic s] at he'
  exact hs.le.not_gt he'

theorem Clear.no_orbit (h : Clear f) {z T} (he : ClosedOrbit f z T) : False := by
  obtain ⟨p,hp,hd,hm,_⟩ := he.encloses
  rcases h p hp with hn|⟨hn,ht,hc|⟨v,hc⟩⟩
  · linarith only [hn,hd,sq_nonneg (tr f p)]
  · exact hd.not_gt hc
  exact hc.excludes he hp hn hm

theorem Permitted.dichotomy (h : Permitted f p) (hd : 0 < det f p) (ht : tr f p ≠ 0) :
    (∃ v, v ≠ 0 ∧ rotation f p v = 0 ∧ ang f v = 0) ∨ ∃ v, Strong f p v := by
  rcases h with h|h
  swap; exact .inr h
  obtain ⟨v,hn,hv⟩ := eigen h.le
  by_cases ha : ang f v = 0
  · exact .inl ⟨v,hn,hv,ha⟩
  right
  apply strong_orient (v:=v) hd
  simpa [hv] using mul_pos (sq_pos_of_ne_zero ha) (radius_pos hd ht)

theorem Clear.cuts (h : Clear f) {g : Coeff} {N : Network g} {G : Space → Plane}
    (hc : N.Chart f G) : N.Cuts f G := by
  intro p hp hd
  obtain ⟨hn,ht,ha⟩ := (h p hp).resolve_left hd.not_gt
  rcases ha.dichotomy hn ht with ⟨v,hv,hr,hh⟩|⟨v,hv⟩
  · refine ⟨v,hc.invariant_line hp hn hv ?_⟩
    intro t
    rw [sweep hp,hr,hh,mul_zero,mul_zero,add_zero]
  exact ⟨v,hc.strict_line p v fun _ hq he => hv.cross hp hn (hc.outer hp hn hq) he⟩

theorem Clear.not_interior (h : Clear f) (hv : vel f p = 0) (hd : 0 < det f p)
    (N : Network f) : ¬N.Interior := fun hN =>
  (h.cuts (N.chart hN)).impossible (N.chart hN) hv hd

end Chambers.Collar