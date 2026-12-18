import SpokeProject261
import ShiftClean261

/-! Secant coordinates separate the two periodic nests. At the
    leftmost point of a marked orbit the first velocity vanishes
    and the moving rail is strictly positive. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine Wheel
variable {a : Pair} {i e t : ℝ} {p : Plane} {K : Set Plane}

theorem RailData.on_right (h : a.RailData) (hi : i^2=1)
    (hg : Guard (a.atMark i e) K) (hk : (field (a.atMark i e)).PeriodicOrbit K)
    (hp : p∈K) : i*a.ρ-1<p.1 := by
  obtain ⟨q,hq,hmin⟩ := hg.finiteSize.exists_isMinOn ⟨p,hp⟩ continuous_fst.continuousOn
  have hr := RegularRim.of_orbit hk
  let r := a.rail h.good h.skew hi e
  have hb := hg.orbit_rim hk hq
  have hd := r.moving_pos hg (fun s hs hv => (hr s hs hv).elim) (Guard.rim_closure hb) (hr q hb)
  obtain ⟨z,T,hz,hK⟩ := Lift.of_periodic hk
  have he := lift_eq hK
  obtain ⟨u,hu⟩ := he.symm.subset hq
  change affine (z u)=q at hu
  have hl : IsLocalMin (fun u => (affine (z u)).1) u := by
    apply Eventually.of_forall
    intro v
    change (affine (z u)).1 ≤ (affine (z v)).1
    rw [hu]
    exact hmin (he.subset (mem_range_self v))
  have hder := (hasFDerivAt_fst (𝕜:=ℝ) (p:=affine (z u))).comp_hasDerivAt u
    (hz.toTrajectory.affine_rate (hz.interior u).ne')
  have hh := hl.hasDerivAt_eq_zero hder
  change (z u).2 * (vel (a.atMark i e) (affine (z u))).1=0 at hh
  rw [hu,r.field] at hh
  have ha := (mul_eq_zero.mp hh).resolve_left (hz.interior u).ne'
  have hy : q.2=0 := (mul_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right hd.ne')).resolve_left
    (neg_ne_zero.mpr r.scale.ne')
  change 0 < q.1+(1-i*a.ρ)-(i*a.μ)*q.2 at hd
  rw [hy,mul_zero,sub_zero] at hd
  exact (show i*a.ρ-1<q.1 by linarith).trans_le (hmin hp)

theorem RailData.side (h : a.RailData) (hi : i^2=1)
    (hk : (field (a.form e)).PeriodicOrbit K) (hs : FourCycles.Surrounds K (i,0))
    (hp : p∈K) : i*a.ρ < i*p.1 := by
  have hc := a.frame hi e
  have ht : Tests.At (a.form e) (i,0) := ⟨a.root hi,a.regular_axis h.good hi,.inr ⟨K,hk,hs⟩⟩
  have hF : Node.Focus (jac (a.form e) (i,0)) := by
    simpa [Node.Focus,trace_jac,determinant_jac,field_trace,field_det] using (Duplex.good ht).2
  have hr := rotor_push (a.root hi) hF hc (base hi) (a.aligned h.good hi e)
  have hv := FourCycles.Conjugacy.surrounds_map hc.conjugacy.map hs
  change FourCycles.Surrounds _ (act (reflect i) (i,0)+(-1,0)) at hv
  rw [base hi] at hv
  have hf := hc.conjugacy.periodic hk
  have hu := h.on_right hi (periodic_guard hr (mark_index h.good hi e) hf hv) hf
    (mem_image_of_mem hc.conjugacy.map hp)
  change i*a.ρ-1<(act (reflect i) p+(-1,0)).1 at hu
  simp [act,reflect] at hu
  linarith

end Chambers.Twin.Pair