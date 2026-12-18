import Boundary261
import Signs261
import Hyper261
import FourCycles.FlightSlope

/-! A strictly positive projection of the homogeneous velocity gives
separating transverse planes for the compactified flow. A circuit may
use arcs at infinity, where the planes alone cannot order saddles.
Within either open half the angular primitive gives the missing order. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers

def projection (a b : ℝ) (p : Plane) : ℝ := a*p.1 + b*p.2

def Direct (a b : ℝ) (f : Coeff) : Prop :=
  ∀ z : Space, z ≠ 0 → 0 < projection a b (hom f z.1 z.2)

theorem nonzero_disk {z : Space} (h : z ∈ disk) : z ≠ 0 := by
  intro he
  simp [he,disk] at h

namespace Direct
variable {f : Coeff} {a b : ℝ}

def line (a b c : ℝ) (z : Space) : ℝ := projection a b z.1 - c*z.2

theorem line_continuous (a b c : ℝ) : Continuous (line a b c) := by
  unfold line projection
  fun_prop

theorem no_zero (h : Direct a b f) (p : Plane) : vel f p ≠ 0 := by
  have q := h (p,1) (by simp)
  change 0 < projection a b (vel f p) at q
  intro he
  simp [he,projection] at q

theorem leading (h : Direct a b f) : LeadingRegular f := by
  intro p hp he
  have q := h (p,0) (by simp [hp])
  simp [he,projection] at q

theorem endpoint (h : Direct a b f) {z : Space} (hz : saddle f z) :
    z.2 = 0 ∧ projection a b z.1 ≠ 0 := by
  have hw : z.2 = 0 := by
    by_contra hn
    exact h.no_zero _ (finite_zero hn hz.2.1).2
  refine ⟨hw, fun he => ?_⟩
  have e := congrArg (fun w : Space => projection a b w.1) hz.2.1
  have eq : projection a b (hom f z.1 z.2) = 0 := by
    dsimp [compact,projection] at he e ⊢
    linear_combination e + radial f z * he
  exact (h z (nonzero_disk hz.1)).ne' eq

theorem rate {z : ℝ → Space} (hz : Trajectory f z) (a b c t : ℝ) :
    HasDerivAt (line a b c ∘ z)
      (projection a b (hom f (z t).1 (z t).2) -
       radial f (z t)*line a b c (z t)) t := by
  have d := (((hz.X t).const_mul a).add ((hz.Y t).const_mul b)).sub
    ((hz.W t).const_mul c)
  convert d using 1 <;> try rfl
  simp only [projection,compact,line]
  ring

theorem later (h : Direct a b f) {z : ℝ → Space} (hz : Trajectory f z)
    (c : ℝ) {s t : ℝ} (hst : s < t) (hs : 0 ≤ line a b c (z s)) :
    0 < line a b c (z t) := by
  apply FourCycles.Excursion.upcross (f:=line a b c ∘ z) hst
    (fun r _ => (rate hz a b c r).differentiableAt) _ hs
  intro r _ hr
  change line a b c (z r) = 0 at hr
  rw [(rate hz a b c r).deriv,hr,mul_zero,sub_zero]
  exact h (z r) (nonzero_disk (hz.mem r))

theorem no_orbit (h : Direct a b f) {z : ℝ → Space} {T : ℝ}
    (hz : ClosedOrbit f z T) : False := by
  obtain ⟨t,ht⟩ := hz.visits_interior
  let c := projection a b (z t).1 / (z t).2
  have he : line a b c (z t) = 0 := by simp [line,c,ht.ne']
  have := h.later hz.toTrajectory c (lt_add_of_pos_right t hz.pos) he.ge
  rw [hz.periodic t,he] at this
  exact lt_irrefl _ this

private def forward (a b : ℝ) (f : Coeff) (u v : Space) : Prop :=
  (0 < projection a b u.1 → 0 < projection a b v.1) ∧
  ((0 < projection a b u.1 ↔ 0 < projection a b v.1) →
    primitive f u < primitive f v)

private theorem ordered (h : Direct a b f) {u v : Space} (e : edge f u v) :
    forward a b f u v := by
  obtain ⟨hu,hv,z,hz,l,r⟩ := e
  obtain ⟨hu₀,hup⟩ := h.endpoint hu
  obtain ⟨hv₀,hvp⟩ := h.endpoint hv
  have l' (c : ℝ) : Tendsto (line a b c ∘ z) atBot (𝓝 (projection a b u.1)) := by
    convert ((line_continuous a b c).tendsto u).comp l using 1
    simp [line,hu₀]
  have r' (c : ℝ) : Tendsto (line a b c ∘ z) atTop (𝓝 (projection a b v.1)) := by
    convert ((line_continuous a b c).tendsto v).comp r using 1
    simp [line,hv₀]
  have pos (c t : ℝ) (ht : 0 ≤ line a b c (z t)) : 0 < projection a b v.1 := by
    apply lt_of_le_of_ne _ hvp.symm
    exact ge_of_tendsto (r' c) ((eventually_gt_atTop t).mono
      fun s hs => (h.later hz c hs ht).le)
  constructor
  · intro ha
    obtain ⟨t,ht⟩ := ((l' 0).eventually (eventually_gt_nhds ha)).exists
    exact pos 0 t ht.le
  · intro hab
    by_cases hb : ∀ t, (z t).2 = 0
    · exact ends_lt (hz.boundary_increase hb)
        (((continuous_primitive f).tendsto u).comp l)
        (((continuous_primitive f).tendsto v).comp r)
    push Not at hb
    obtain ⟨t,ht⟩ := hb
    let c := projection a b (z t).1 / (z t).2
    have he : line a b c (z t) = 0 := by simp [line,c,ht]
    have ha := hab.mpr (pos c t he.ge)
    obtain ⟨s,hs,hst⟩ := (((l' c).eventually (eventually_gt_nhds ha)).and
      (eventually_lt_atBot t)).exists
    exact ((h.later hz c hst hs.le).ne' he).elim

theorem no_circuit (h : Direct a b f) : ¬circuit f := by
  have walk : ∀ u v, Relation.TransGen (edge f) u v → forward a b f u v := by
    intro u v paths
    induction paths with
    | single e => exact ordered h e
    | tail _ e ih =>
      have hk := ordered h e
      refine ⟨fun hu => hk.1 (ih.1 hu), fun huv => ?_⟩
      exact (ih.2 ⟨ih.1,fun hx => huv.mpr (hk.1 hx)⟩).trans
        (hk.2 ⟨hk.1,fun hx => ih.1 (huv.mpr hx)⟩)
  rintro ⟨u,hu⟩
  exact lt_irrefl _ ((walk _ _ hu).2 Iff.rfl)

theorem persists (h : Direct a b f) : ∀ᶠ g in 𝓝 f, Direct a b g := by
  have hc : Continuous (fun v : Coeff × Space =>
      projection a b (hom v.1 v.2.1 v.2.2)) := by
    unfold projection hom
    fun_prop
  have hh : ∀ᶠ g in 𝓝 f, ∀ z ∈ Metric.sphere (0 : Space) 1,
      0 < projection a b (hom g z.1 z.2) := by
    apply (isCompact_sphere (0:Space) 1).eventually_forall_of_forall_eventually
    intro z hz
    have hn : z ≠ 0 := by rintro rfl; simp at hz
    exact continuousAt_const.eventually_lt (hc.continuousAt (x:=(f,z))) (h z hn)
  filter_upwards [hh] with g hg
  intro z hz
  let t := ‖z‖⁻¹
  have hp : 0 < t := inv_pos.mpr (norm_pos_iff.mpr hz)
  have hs : t • z ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hp]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)
  have ineq := hg _ hs
  have hs' : projection a b (hom g (t • z).1 (t • z).2) =
      t^2*projection a b (hom g z.1 z.2) := by
    change projection a b (hom g (t*z.1.1,t*z.1.2) (t*z.2)) = _
    rw [hom_scale]
    simp only [projection]
    ring
  rw [hs'] at ineq
  exact pos_of_mul_pos_right ineq (sq_nonneg t)

theorem regular (h : Direct a b f) (hd : delta f ≠ 0) : f ∈ U := by
  apply mem_of_eventually
  filter_upwards [h.persists,good_infinity_persists (infinity_regular h.leading hd)]
    with g hg hi
  rintro (h₁ | h₂ | h₃ | h₄)
  · obtain ⟨p,hp,_⟩ := h₁
    exact hg.no_zero _ hp
  · exact hi h₂
  · obtain ⟨z,T,hz,_⟩ := h₃
    exact hg.no_orbit hz
  · exact hg.no_circuit h₄

end Direct
end Chambers
