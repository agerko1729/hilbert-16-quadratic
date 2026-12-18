import SaddleForm261
import SaddleStrip261
import Equilibrium261
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The complete dynamical exclusion in the chart of two finite
saddles and negative leading class. We transform the velocity
by the same inverse matrix as the points. The independent left
matrix in the algebraic normal form stays in the equation. -/
open Filter Set
open scoped Topology
namespace Chambers
noncomputable section

private theorem strip_rate {f : Coeff} {z : ℝ → Space} (hz : Trajectory f z)
    {t : ℝ} (hn : (z t).2 ≠ 0) :
    HasDerivAt (fun s => affine (z s)) ((z t).2 • vel f (affine (z t))) t := by
  have hx := (hz.X t).div (hz.W t) hn
  have hy := (hz.Y t).div (hz.W t) hn
  apply (hx.prodMk hy).congr_deriv
  unfold compact
  rw [hom_affine hn]
  ext <;> simp <;> field_simp <;> ring

namespace Strip
open Chambers.Affine

structure Chart (f : Coeff) where
  model : Strip
  N : Matrix2
  tr : Plane
  pos : 0 < determinant N
  eqn : ∀ p, model.v (act (inv N) (p-tr)) = act (inv N) (vel f p)

variable {f : Coeff}

theorem chart_exists (hi : ¬ badInfinity f) (hs : ∀ p, vel f p = 0 → det f p < 0)
    (hl : leadingTag f = -2) : Nonempty (Chart f) := by
  obtain ⟨N,u,M,c,d,h,k,hN,hM,hc,hk,hd,eqn⟩ := SaddleForm.normal_form hi hs hl
  let V := compose (inv N) M
  have he : 0 < determinant (inv N) := by
    have he := det_comp N (inv N)
    rw [comp_inv N hN.ne',show determinant Id2 = 1 by norm_num [Id2,determinant,wedge]] at he
    exact (mul_pos_iff_of_pos_left hN).mp (he ▸ zero_lt_one)
  have he' : V.1.1*V.2.2 - V.2.1*V.1.2 < 0 := by
    rw [mul_comm V.2.1]
    change determinant V < 0
    rw [show determinant V = _ from det_comp _ _]
    exact mul_neg_of_pos_of_neg he hM
  let S : Strip := ⟨V.1.1,V.2.1,V.1.2,V.2.2,c,d,h,k,he',hc,hk,hd⟩
  refine ⟨⟨S,N,u,hN,?_⟩⟩
  intro p
  let q := act (inv N) (p-u)
  have h1 : act N q + u = p := by rw [show act N q = p-u from act_inv _ _ hN.ne', sub_add_cancel]
  have h2 : S.v q = act V (vel (SaddleForm.standard c d h k) q) := by
    rw [SaddleForm.standard_vel c d h k q.1 q.2]
    rfl
  change S.v q = act (inv N) (vel f p)
  rw [h2,show V = compose (inv N) M from rfl,act_comp,←SaddleForm.vel_left,←eqn,
      SaddleForm.vel_right,h1]

namespace Chart

variable (C : Chart f)

def map (p : Space) : Plane := act (inv C.N) (affine p-C.tr)

theorem cont {p : Space} (hp : p.2 ≠ 0) : ContinuousAt C.map p := by
  unfold map act affine
  fun_prop

theorem zero {p : Space} (hp : p.2 ≠ 0) (he : compact f p = 0) : C.model.v (C.map p) = 0 := by
  rw [map,C.eqn,(finite_zero hp he).2,act_zero]

theorem flow {z : ℝ → Space} (hz : Trajectory f z) (h₀ : ∃ t, 0 < (z t).2) :
    C.model.Flow (C.map ∘ z) (fun t => (z t).2) := by
  have hw := Barrier.stays_interior hz h₀
  have hd (t : ℝ) :
      HasDerivAt (C.map ∘ z) ((z t).2 • C.model.v (C.map (z t))) t := by
    rw [map,C.eqn,←act_scale]
    have he := (strip_rate hz (hw t).ne').sub_const C.tr
    have hx : HasDerivAt (fun t => (affine (z t)-C.tr).1)
        ((z t).2 • vel f (affine (z t))).1 t := by
      simpa using he.hasFDerivAt.fst.hasDerivAt
    have hy : HasDerivAt (fun t => (affine (z t)-C.tr).2)
        ((z t).2 • vel f (affine (z t))).2 t := by
      simpa using he.hasFDerivAt.snd.hasDerivAt
    exact ((hx.const_mul (inv C.N).1.1).add (hy.const_mul (inv C.N).2.1)).prodMk
      ((hx.const_mul (inv C.N).1.2).add (hy.const_mul (inv C.N).2.2))
  refine ⟨fun t => (hz.W t).differentiableAt,hw,?_,?_,?_⟩
  · intro t; simpa using (hd t).hasFDerivAt.fst.hasDerivAt
  · intro t; simpa using (hd t).hasFDerivAt.snd.hasDerivAt
  intro t h
  change C.model.v (C.map (z t)) = 0 at h
  rw [map,C.eqn] at h
  have he : vel f (affine (z t)) = 0 := by
    have he := congrArg (act C.N) h
    rwa [act_inv C.N _ C.pos.ne',act_zero] at he
  have hh : hom f (z t).1 (z t).2 = 0 := by rw [hom_affine (hw t).ne',he,smul_zero]
  exact hz.moving t (by simp [compact,radial,hh])

include C

theorem no_orbit {z : ℝ → Space} {T : ℝ} (hz : ClosedOrbit f z T) : False := by
  exact (C.flow hz.toTrajectory hz.visits_interior).no_periodic hz.pos
    (fun t => congrArg C.map (hz.periodic t))

theorem no_circuit (hl : leadingTag f = -2) : ¬ circuit f := by
  apply no_circuit_of_increases (fun p => C.model.orient * (C.map p).1)
  rintro u v ⟨hu,hv,z,hz,ha,hb⟩
  have h₁ := negative_no_boundary_saddle f hl _ hu
  have h₂ := negative_no_boundary_saddle f hl _ hv
  have h₀ : ∃ t, 0 < (z t).2 :=
    (((continuous_snd.tendsto u).comp ha).eventually (eventually_gt_nhds h₁)).exists
  apply (C.flow hz h₀).order_ends (C.zero h₁.ne' hu.2.1) (C.zero h₂.ne' hv.2.1)
  · exact (C.cont h₁.ne').tendsto.comp ha
  · exact (C.cont h₂.ne').tendsto.comp hb

end Chart
end Strip

namespace SaddleForm

theorem domain_open : IsOpen domain := by
  apply isOpen_iff_mem_nhds.mpr
  intro f hf
  have hl := ((infinity_regular_iff _).mp (infinity_good hf.2)).1
  have hs : SimpleZeros f := fun p hp => (hf.1 p hp).ne
  obtain ⟨b,hb,hbij⟩ := Zeros.exists_bijections hl hs
  have hh : ∀ᶠ g in 𝓝 f, ∀ p ∈ zeros f, det g (b p g) < 0 := by
    apply (Zeros.finite hl hs).eventually_all.mpr
    intro p hp
    have he := (hb p hp).continuous.tendsto
    rw [(hb p hp).start] at he
    exact (tendsto_id.prodMk_nhds he).eventually
      (Zeros.det_continuous.continuousAt.eventually_lt continuousAt_const (hf.1 p hp))
  filter_upwards [Zeros.leading_persists hl,hbij,hh] with g hg he h'
  refine ⟨?_,hg.2.trans hf.2⟩
  intro q hq
  obtain ⟨p,hp,rfl⟩ := he.2.2 hq
  exact h' p hp

theorem no_closed_orbit {f : Coeff} (h : f ∈ domain) {z : ℝ → Space} {T : ℝ}
    (hc : ClosedOrbit f z T) : False := by
  obtain ⟨C⟩ := Strip.chart_exists (infinity_good h.2) h.1 h.2
  exact C.no_orbit hc

theorem exclude_events {f : Coeff} (h : f ∈ domain) : f ∉ events := by
  rintro (⟨p,hp,h'|h'⟩|hi|⟨z,T,hc,_⟩|hc)
  · exact (h.1 p hp).ne h'
  · exact (h.1 p hp).not_gt h'.1
  · exact infinity_good h.2 hi
  · exact no_closed_orbit h hc
  · obtain ⟨C⟩ := Strip.chart_exists (infinity_good h.2) h.1 h.2
    exact C.no_circuit h.2 hc

theorem subset_U : domain ⊆ U := by
  intro f hf
  exact mem_of_eventually ((domain_open.eventually_mem hf).mono fun _ h => exclude_events h)

end SaddleForm

theorem two_saddles_regular {f : Coeff} (_hi : ¬ badInfinity f)
    (hs : ∀ p : Plane, vel f p = 0 → det f p < 0) (hl : leadingTag f = -2) : f ∈ U :=
  SaddleForm.subset_U ⟨hs,hl⟩

end
end Chambers
