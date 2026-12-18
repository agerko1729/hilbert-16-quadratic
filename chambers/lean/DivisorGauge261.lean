import Divisor261
import DulacBoundary261

/-! A homogeneous divisor gives a cut on the compactification.
Its boundary signs sometimes rule out a circuit through infinity
without any comparison of trajectories. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Divisor
variable {f : Coeff}

def psi (f : Coeff) (b : ℝ) (U : Space → ℝ) (z : Space) :=
  U z * Dulac.tau f z + b * fderiv ℝ U z (hom f z.1 z.2,0)

structure Gauge (f : Coeff) where
  U : Space → ℝ
  b : ℝ
  dim : ℝ
  ne : b ≠ 0
  origin : vel f 0 = 0
  weak : tr f 0 = 0
  value : U (0,1) ≠ 0
  smooth : ContDiff ℝ 1 U
  euler : ∀ z, fderiv ℝ U z z = dim * U z
  pos : ∀ z, z.1 ≠ 0 → 0 < psi f b U z

namespace Gauge
variable (C : Gauge f) {N : Network f} {p : Plane} {z : Space}

theorem diff : Differentiable ℝ C.U := C.smooth.differentiable one_ne_zero

theorem affine_psi (s : ℝ) (x : Plane) :
    phi f (fun q => s*C.U (q,1)) C.b x = s * psi f C.b C.U (x,1) := by
  let V := fun q : Plane => s*C.U (q,1)
  have hv : Differentiable ℝ V := by
    have hd := C.diff
    unfold V
    fun_prop
  let r := Flux.ray x (vel f x)
  have hr : HasDerivAt r (vel f x) 0 := Flux.ray_deriv _ _ _
  have hr₀ : r 0 = x := by simp [r,Flux.ray]
  have hw := (hv x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hr hr₀.symm
  have hd := (C.diff (x,1)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (hr.prodMk (hasDerivAt_const 0 (1:ℝ))) (by simp [hr₀])
  have he := hw.unique (hd.const_mul s)
  change V x*tr f x+C.b*fderiv ℝ V x (vel f x) = _
  rw [he]
  unfold V psi tr Dulac.tau vel
  dsimp only
  ring

theorem zero : psi f C.b C.U (0,1) = 0 := by
  have h := C.affine_psi 1 0
  simpa [phi,C.origin,C.weak] using h.symm

def test {s : ℝ} {m v : Plane} (hs : s ≠ 0) (hv : v ≠ 0)
    (h : ∀ t ≥ (0:ℝ), 0 < s*C.U (m+t • v,1)) : Test f m where
  a := s
  b := C.b
  v := v
  V q := s*C.U (q,1)
  nonzero := mul_ne_zero hs C.ne
  smooth := contDiff_const.mul (C.smooth.comp (contDiff_id.prodMk contDiff_const))
  ne := hv
  ray := h
  nonneg x := by
    rw [C.affine_psi,←mul_assoc]
    by_cases he : x=0
    · simp [he,C.zero]
    exact (mul_pos (mul_self_pos.mpr hs) (C.pos (x,1) he)).le
  pos x h := by
    rw [C.affine_psi,←mul_assoc]
    apply mul_pos (mul_self_pos.mpr hs)
    apply C.pos
    change x ≠ 0
    intro he
    simp [he,hs,C.origin,C.value] at h

include C in
theorem only {x : Plane} (hv : vel f x=0) (ht : tr f x=0) : x=0 := by
  by_contra he
  have ha := C.pos (x,1) he
  have hh := C.affine_psi 1 x
  simp [phi,hv,ht] at hh
  exact ha.ne hh

include C in
theorem unique : Network.WeakUnique f := by
  rintro p ⟨hp,_,ht⟩ q ⟨hq,_,hu⟩
  exact (C.only hp ht).trans (C.only hq hu).symm

theorem flow_rate (z : Space) :
    C.b*fderiv ℝ C.U z (compact f z) =
      psi f C.b C.U z - (Dulac.tau f z+C.b*C.dim*radial f z)*C.U z := by
  have he : compact f z = (hom f z.1 z.2,0) - radial f z • z := by ext <;> simp [compact]
  rw [he,map_sub,map_smul,smul_eq_mul,C.euler,psi]
  ring

theorem crosses (hm : z ∈ disk) (he : C.U z = 0) : 0 < C.b*fderiv ℝ C.U z (compact f z) := by
  rw [C.flow_rate,he,mul_zero,sub_zero]
  apply C.pos
  intro hz
  have ht := hm.1
  simp [hz] at ht
  have hw : z.2 = 1 := ht.resolve_right (by linarith [hm.2])
  exact C.value (by rwa [show z = (0,1) from Prod.ext hz hw] at he)

theorem side : N.Sided (fun z => C.b * C.U z) := by
  apply N.sided_of_up (fun _ _ => continuousAt_const.mul C.smooth.continuous.continuousAt)
  · intro p hp he
    obtain ⟨hm,hz,_⟩ := N.isSaddle hp
    have hh := C.crosses hm ((mul_eq_zero.mp he).resolve_left C.ne)
    simp [hz] at hh
  · exact fun _ _ _ e t =>
      (((C.diff _).hasFDerivAt.comp_hasDerivAt t (e.orbit.ode t)).const_mul C.b).differentiableAt
  intro _ _ z e t he
  have hd := ((C.diff _).hasFDerivAt.comp_hasDerivAt t (e.orbit.ode t)).const_mul C.b
  change 0 < deriv (fun t => C.b * (C.U ∘ z) t) t
  rw [hd.deriv]
  exact C.crosses (e.orbit.mem t) ((mul_eq_zero.mp he).resolve_left C.ne)

theorem same {x y : Space} (hx : x ∈ N.support) (hy : y ∈ N.support) : 0 < C.U x*C.U y := by
  have he : 0 < (C.b*C.U x)*(C.b*C.U y) := by
    rcases C.side (N:=N) with h|h
    · exact mul_pos (h _ hx) (h _ hy)
    exact mul_pos_of_neg_of_neg (h _ hx) (h _ hy)
  rw [mul_mul_mul_comm] at he
  exact pos_of_mul_pos_right he (mul_self_nonneg _)

def Poles := ∃ k : ℝ, ∀ u, saddle f (u,0) → 0 < (k*C.U (u,0))*turn f u

theorem poles (hn : -3 ≤ C.b*C.dim) : C.Poles := by
  refine ⟨1,?_⟩
  intro p hp
  obtain ⟨hs,he,_,ht⟩ := Equator.data hp
  have hz := C.pos (p,0) he
  have hv := C.flow_rate (p,0)
  rw [Dulac.trace_boundary _ _ hs,hp.2.1,map_zero,mul_zero] at hv
  have hl : 0 ≤ 3 + C.b*C.dim := by linarith
  have hh : 0 < (turn f p + (3+C.b*C.dim)*radial f (p,0)) * C.U (p,0) := by linarith
  rw [one_mul]
  rcases mul_pos_iff.mp ht with h|h
  · exact mul_pos (pos_of_mul_pos_right hh (add_nonneg h.1.le (mul_nonneg hl h.2.le))) h.1
  exact mul_pos_of_neg_of_neg (neg_of_mul_pos_right hh
    (add_nonpos h.1.le (mul_nonpos_of_nonneg_of_nonpos hl h.2.le))) h.1

theorem inside (hb : C.Poles) : N.Interior := by
  obtain ⟨k,hk⟩ := hb
  have h : N.Sided Prod.snd := by
    apply N.height.sided
    rintro ⟨p,u⟩ ⟨q,v⟩ z e hz
    have hu : u = 0 := tendsto_nhds_unique ((continuous_snd.tendsto _).comp e.start)
      (tendsto_const_nhds.congr' (Eventually.of_forall (fun t => (hz t).symm)))
    have hv : v = 0 := tendsto_nhds_unique ((continuous_snd.tendsto _).comp e.stop)
      (tendsto_const_nhds.congr' (Eventually.of_forall (fun t => (hz t).symm)))
    subst u; subst v
    obtain ⟨hp,hq⟩ := Dulac.boundary_turn e hz
    have h₁ := pos_of_mul_pos_left (hk p (N.isSaddle e.left)) hp.le
    have h₂ := neg_of_mul_pos_left (hk q (N.isSaddle e.right)) hq.le
    have he := mul_neg_of_pos_of_neg h₁ h₂
    rw [mul_mul_mul_comm] at he
    exact he.not_ge (mul_nonneg (mul_self_nonneg _)
      (C.same (N.knot_mem e.left) (N.knot_mem e.right)).le)
  rcases h with h|h
  · exact h
  obtain ⟨p,hp⟩ := N.inhabit
  exact ((h _ (N.knot_mem hp)).not_ge (N.isSaddle hp).1.2).elim

end Gauge
end Chambers.Divisor
