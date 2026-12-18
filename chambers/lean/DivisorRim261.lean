import WheelGraph261
import PivotTransport261

/-! Differentiating the radial graph at a moving point. Its
derivative is a positive multiple of the vector field. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f : Coeff} {K : Set Plane}

namespace Face
variable (B : Face) (h : Guard f K)

theorem dir_deriv (t : ℝ) : HasDerivAt B.dir (perp B.e) t := by
  have he : B.dir = fun r => B.e + r • perp B.e := by
    funext r
    ext <;> simp [dir,M,act] <;> ring
  rw [he]
  simpa using ((hasDerivAt_id' t).smul_const (perp B.e)).const_add B.e

theorem boundary_start (hx : B.e ∈ rim K) : B.boundary h 0 = B.e := by
  rw [boundary,B.starts h hx,B.mid]

theorem boundary_d (t : ℝ) (ht : 0 < spin f (B.boundary h t)) :
    ∃ k > (0:ℝ), HasDerivAt (B.boundary h) (k • vel f (B.boundary h t)) t := by
  let x := B.radius h t
  let u := B.angular f x t
  have hu : 0 < u := B.positive h.toRotor _ _ ht
  refine ⟨u⁻¹,inv_pos.mpr hu,?_⟩
  have hd := (B.rim_d h ht).smul (B.dir_deriv t)
  apply hd.congr_deriv
  have hp : act B.N (perp B.e) = (0,1) := by
    rw [show perp B.e = act B.M (0,1) by simp [act,M], N,inv_act _ _ B.posM.ne']
  have hv : act B.N (B.dir t) = (1,t) := inv_act B.M _ B.posM.ne'
  have hk : Injective (act B.N) := by
    intro v w he
    have he' := congrArg (act B.M) he
    simpa only [N,act_inv _ _ B.posM.ne'] using he'
  apply hk
  rw [act_add,act_scale,act_scale,act_scale,hp,hv,←B.speed,boundary,B.point_frame,
    Polar.polar (B.base h.toRotor)]
  have he : B.slopeAt h t = x*B.growth f x t/u := rfl
  rw [he]
  ext <;> simp <;> field_simp <;> dsimp only [u,angular,Polar.rate,Polar.K,Polar.H,growth,x]
  ring

theorem boundary_injective : Injective (B.boundary h) := by
  intro r t he
  have h' := congrArg B.u he
  have hu (s) : B.u (B.boundary h s) = s := by simp [boundary,u_point,(B.pos h s).ne']
  simpa only [hu] using h'

end Face

/-- A continuous potential on the rim cannot rise on all its
moving arcs, even when some corners are equilibria. -/
theorem Guard.no_rise (h : Guard f K) (hf : (zeros f).Finite)
    (F : Plane → ℝ) (hc : ∀ p ∈ rim K, ContinuousAt F p)
    (hs : ∀ z : ℝ → Plane, ∀ t k : ℝ, 0 < k → z t ∈ rim K → 0 < spin f (z t) →
      HasDerivAt z (k • vel f (z t)) t → 0 < deriv (F ∘ z) t) : False := by
  obtain ⟨r,_,hr⟩ := h.point (p:=(1,0)) (by simp)
  obtain ⟨p,hp,hm⟩ := h.compact_rim.exists_isMaxOn ⟨_,hr⟩ (fun x hx => (hc x hx).continuousWithinAt)
  let B : Face := ⟨p,h.nonzero hp.1⟩
  let z := B.boundary h
  have hstart : z 0 = p := B.boundary_start h hp
  have hfin : (z ⁻¹' zeros f).Finite := hf.preimage (B.boundary_injective h).injOn
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), t ≠ 0 → vel f (z t) ≠ 0 := by
    filter_upwards [(hfin.sdiff (t:={0})).isClosed.isOpen_compl.mem_nhds (show (0:ℝ) ∈
      ((z ⁻¹' zeros f) \ {0})ᶜ by simp)] with t ht hn he
    exact ht ⟨he,hn⟩
  obtain ⟨a,ha,hs'⟩ := Metric.eventually_nhds_iff.mp ht
  have hf' : Continuous (F ∘ z) := continuous_iff_continuousAt.mpr fun t =>
    (hc _ (B.mem h t)).comp (B.continuous_boundary h).continuousAt
  have he : StrictMonoOn (F ∘ z) (Icc 0 a) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hf'.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    have hmove := hs' (show dist t 0 < a by simpa [Real.dist_eq,abs_of_pos ht.1] using ht.2) ht.1.ne'
    have hv := (h.moving (B.mem h t)).resolve_right hmove
    obtain ⟨k,hk,hd⟩ := B.boundary_d h t hv
    exact hs z t k hk (B.mem h t) hv hd
  have hh := he (left_mem_Icc.mpr ha.le) (right_mem_Icc.mpr ha.le) ha
  change F (z 0) < F (z a) at hh
  rw [hstart] at hh
  exact hh.not_ge (hm (B.mem h a))

end Chambers.Wheel
