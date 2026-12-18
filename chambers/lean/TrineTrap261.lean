import TrineFavor261
import TraceBound261

/-! Forward invariance of the transferred region. Stopping at
the first escape avoids extending the coordinate map beyond its
open half-plane. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Trine.Data
open Chambers.Affine Wheel Lift
variable {w r : Data} {x a u : ℝ → ℝ} {K : Set Plane} {z : ℝ → Space} {s t : ℝ}

theorem Good.cU₃ (h : w.Good) (hx : ContinuousAt x t) (hu : ContinuousAt u t) (hh : 0 < x t) :
    ContinuousAt (fun t => w.U₃ (x t) (u t)) t := by
  have ha := h.bounds.scale hh.le
  have h₀ := w.cH
  have h₁ := (ha.1.trans (ha.2.1.trans ha.2.2.1)).ne'
  have h₂ := ha.1.ne'
  have h₃ := (ha.1.trans ha.2.1).ne'
  unfold U₃ J C₁ U₂ P B₁
  fun_prop (disch := assumption)

namespace Favors
variable (h : w.Favors r)
include h

theorem cSpeed (hx : ContinuousAt x t) (hu : ContinuousAt u t) (ha : ContinuousAt a t)
    (hh : 0 < x t) : ContinuousAt (fun t => w.speed r (x t) (u t) (a t)) t := by
  have h₁ := h.early.cU₃ hx hu hh
  have h₂ := h.late.cU₃ hx hu hh
  have h₃ := w.cH
  have h₄ := r.cH
  have hn := (h.late.bounds.positive hh.le).ne'
  have ht := hh.ne'
  have hv : Continuous (vel r.center) := by unfold vel hom;fun_prop
  unfold speed ideal place
  fun_prop (disch := assumption)

def path (w r : Data) (z : ℝ → Space) := w.transfer r ∘ affine ∘ z
def pace (w r : Data) (z : ℝ → Space) (t : ℝ) :=
  w.speed r (w.pz (affine (z t))) (w.pu (affine (z t))) (z t).2

theorem rate (hz : Trajectory w.center z) (hw : 0 < (z t).2) (hy : 0 < w.Y (affine (z t))) :
    HasDerivAt (path w r z) (pace w r z t) t := h.early.transport h.late hy (hz.affine_rate hw.ne')

theorem smooth (hz : Trajectory w.center z) (hw : 0 < (z t).2) (hy : 0 < w.Y (affine (z t))) :
    DifferentiableAt ℝ (path w r z) t ∧ ContinuousAt (deriv (path w r z)) t := by
  have ha := (hz.affine_rate hw.ne').continuousAt
  have hh : deriv (path w r z) =ᶠ[𝓝 t] pace w r z := by
    filter_upwards [continuousAt_const.eventually_lt (w.cY.continuousAt.comp ha) hy] with u hu
    exact (h.rate hz (hz.height_pos hw u) hu).deriv
  have hp : ContinuousAt (pace w r z) t := h.cSpeed
    ((w.cpz hy).comp (f:=affine ∘ z) ha) ((h.early.cpu hy).comp (f:=affine ∘ z) ha)
    hz.cont.snd.continuousAt (one_div_pos.mpr hy)
  exact ⟨(h.rate hz hw hy).differentiableAt,hp.congr_of_eventuallyEq hh⟩

theorem trap (hk : r.Guard K) (hz : Trajectory w.center z) (hw : 0 < (z s).2)
    (hy : 0 < w.Y (affine (z s))) (hp : path w r z s ∈ inner K) (hst : s ≤ t) : z t ∈ w.domain r K := by
  let A := {u | 0 < w.Y (affine (z u)) ∧ path w r z u ∈ inner K}
  have hA : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    rintro u ⟨hy,hi⟩
    have hY := continuousAt_const.eventually_lt (w.cY.comp (affine_cont hz hw)).continuousAt hy
    exact hY.and ((h.rate hz (hz.height_pos hw u) hy).continuousAt.preimage_mem_nhds ((inner_open hk.closed).mem_nhds hi))
  have hin (t : ℝ) (ht : t ∈ A) : z t ∈ w.domain r K :=
    w.inside r h.early h.late (hz.mem t) (hz.height_pos hw t) ht.1 ht.2
  apply hin
  by_contra ht
  obtain ⟨v,⟨hv,he⟩,hm⟩ := (isCompact_Icc.inter_right hA.isClosed_compl).exists_isLeast
    (show (Icc s t ∩ Aᶜ).Nonempty from ⟨t,⟨hst,le_rfl⟩,ht⟩)
  have hs : s < v := lt_of_le_of_ne hv.1 (by rintro rfl;exact he ⟨hy,hp⟩)
  have hpre (u : ℝ) (hu : u ∈ Ico s v) : u ∈ A := by
    by_contra ht;exact hu.2.not_ge (hm ⟨⟨hu.1,hu.2.le.trans hv.2⟩,ht⟩)
  have hj : ∀ᶠ u in 𝓝[<] v, u ∈ A := (show ∀ᶠ u in 𝓝[<] v, u ∈ Ioo s v from Ioo_mem_nhdsLT hs).mono fun u hu => hpre _ ⟨hu.1.le,hu.2⟩
  have hsafe := w.safe r hk h.late
  have hy := hsafe.2.2 _ (hsafe.1.isClosed.mem_of_tendsto
    ((hz.cont.tendsto v).mono_left nhdsWithin_le_nhds) (hj.mono hin))
  have hw' := hz.height_pos hw v
  rw [w.affineY hw'.ne'] at hy
  have hy' := pos_of_mul_pos_right hy hw'.le
  let q := path w r z
  have hd : q v ∈ closure (inner K) := isClosed_closure.mem_of_tendsto
    ((h.rate hz hw' hy').continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hj.mono fun _ h => subset_closure h.2)
  have hq := ((hk.toSweep.closure_cases hd).resolve_left fun hi => he ⟨hy',hi⟩).1
  have hn : vel r.center (q v) ≠ 0 := by
    intro hv
    exact h.late.stop (hk.near _ (.inl hq)).1 (hk.nonzero hq) (by simp [Wheel.spin,wedge,hv]) (by simp [hv])
  let B : Face := ⟨q v,hk.nonzero hq⟩
  apply B.no_touch (q:=q) hk.toRotor rfl (hk.toSweep.moving hq hn) (hk.through _ hq hn) hs
    (fun u hu => (hpre _ hu).2)
  · filter_upwards [continuousAt_const.eventually_lt (w.cY.comp (affine_cont hz hw)).continuousAt hy'] with u hu
    exact h.smooth hz (hz.height_pos hw u) hu
  intro u hu
  have hv : 0 < w.Y (affine (z u)) ∧ q u ∈ K ∪ inner K := by
    rcases hu.2.eq_or_lt with rfl|h'
    · exact ⟨hy',.inl hq⟩
    have hh := hpre _ ⟨hu.1,h'⟩
    exact ⟨hh.1,.inr hh.2⟩
  unfold q
  rw [(h.rate hz (hz.height_pos hw u) hv.1).deriv]
  exact h.spin (one_div_pos.mpr hv.1) (hz.height_pos hw u) (h.side hk hv.2 hv.1)

end Favors
end Chambers.Trine.Data