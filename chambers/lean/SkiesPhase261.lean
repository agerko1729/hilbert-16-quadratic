import SkiesPulse261

/-! Any return about either extreme mark requires strictly
positive shear measured from the invariant nonextreme chord. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Trine.Data.Roots
open Chambers.Affine Chart Wheel
variable {w : Data} (h : w.Roots) {S : Set Space} {z : ℝ → Space}
  {i t T : ℝ}
include h

theorem monotone_pulse (hn : w.phase ≤ 0) (hz : Trajectory w.f z)
    (hy : ∀ t, 0 < -i*y (z t)) (hv : ∀ t, w.Zone (Z (z t))) (ht : 0 < w.W (z t)) :
    let P := fun t => i*w.pulse (z t)
    Monotone P ∧ ¬∃ v, ∀ t, P t = v := by
  let P := fun t => i*w.pulse (z t)
  let A := fun t => 2*Real.exp (-2*(w.W (z t)+w.primitive (Z (z t))))*(-i*y (z t))
  let B := fun t => w.α (Z (z t))*(w.W (z t)+1)-w.phase
  have ha (s : ℝ) : 0 < A s := mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) (hy s)
  have hb (s : ℝ) (hs : 0 < w.W (z s)+1) : 0 < B s :=
    sub_pos.mpr (hn.trans_lt (mul_pos (h.factors (hv s)).2.1 hs))
  have hd (s : ℝ) : HasDerivAt P (A s*max (w.W (z s)+1) 0*w.W (z s)^2*B s) s :=
    ((h.dPulse hz (right_ne_zero_of_mul (hy s).ne') (hv s)).const_mul i).congr_deriv
      (by unfold A B;ring)
  constructor
  · apply monotone_of_deriv_nonneg (fun s => (hd s).differentiableAt)
    intro s
    rw [(hd s).deriv]
    rcases lt_or_ge 0 (w.W (z s)+1) with hs|hs
    · exact mul_nonneg (mul_nonneg (mul_nonneg (ha s).le (le_max_right _ _)) (sq_nonneg _)) (hb s hs).le
    rw [max_eq_right hs,mul_zero,zero_mul,zero_mul]
  rintro ⟨v,hv⟩
  have he := (hd t).deriv
  rw [show P = fun _ => v from funext hv,deriv_const] at he
  have hj := add_pos ht zero_lt_one
  exact (mul_pos (mul_pos (mul_pos (ha t) (lt_max_of_lt_left hj)) (sq_pos_of_pos ht)) (hb t hj)).ne he

theorem period_phase (hz : ClosedOrbit w.f z T)
    (hy : ∀ t, 0 < -i*y (z t)) (hv : ∀ t, w.Zone (Z (z t))) (ht : 0 < w.W (z t)) :
    0 < w.phase := by
  by_contra! hn
  obtain ⟨hm,hf⟩ := h.monotone_pulse hn hz.toTrajectory hy hv ht
  have he (a b : ℝ) : i*w.pulse (z a) ≤ i*w.pulse (z b) := by
    obtain ⟨d,hd,he⟩ := hz.periodic.exists_mem_Ioc hz.pos b a
    rw [he]; exact hm hd.1.le
  exact hf ⟨_,fun s => le_antisymm (he s 0) (he 0 s)⟩

theorem track_phase {N : Network w.f} {a b : Space} (e : N.Track a b z)
    (hy : ∀ q ∈ N.support, 0 < -i*y q) (hv : ∀ t, w.Zone (Z (z t)))
    (hp : ∀ q ∈ N.knots, Z q = 0 ∨ Z q = -w.B) (ht : 0 < w.W (z t)) :
    0 < w.phase := by
  by_contra! hn
  obtain ⟨hm,hf⟩ := h.monotone_pulse hn e.orbit (fun t => hy _ (N.track_mem e t)) hv ht
  have he {l : Filter ℝ} {p : Space} (hk : p ∈ N.knots) (hz : Tendsto z l (𝓝 p)) :
      Tendsto (fun t => i*w.pulse (z t)) l (𝓝 (i*0)) := by
    have hh := right_ne_zero_of_mul (hy _ (N.knot_mem hk)).ne'
    obtain ⟨hc,he⟩ := h.limit_weight (hp _ hk)
    have ht : Tendsto (fun t => w.weight (Z (z t))) l (𝓝 0) :=
      he ▸ hc.tendsto.comp ((cZ' hh).tendsto.comp hz)
    exact (tendsto_const_nhds.squeeze ht (fun t => (h.bound_pulse (hv t)).1)
      (fun t => (h.bound_pulse (hv t)).2)).const_mul i
  exact hf ⟨_,fun s => le_antisymm
    (ge_of_tendsto (he e.right e.stop) ((eventually_ge_atTop s).mono fun _ h => hm h))
    (le_of_tendsto (he e.left e.start) ((eventually_le_atBot s).mono fun _ h => hm h))⟩

theorem upper_phase (hS : Ribbon w.f w.p S) : 0 < w.phase := by
  obtain ⟨q,hq,hb,hv⟩ := h.leftward hS
  have hy : ∀ q ∈ S, 0 < -(1:ℝ)*y q := by
    intro q hq; simpa [y] using h.rot₁ hS hq
  have hw {z : ℝ → Space} (hz : Trajectory w.f z) (hm : ∀ t, z t ∈ S) (t : ℝ) :
      w.Zone (Z (z t)) := .inl (h.strict hS hz hm t)
  rcases hS with ⟨z,_,hz,_,rfl⟩|⟨N,hm,rfl⟩
  · obtain ⟨t,rfl⟩ := hq
    exact h.period_phase hz (fun t => hy _ (mem_range_self t)) (hw hz.toTrajectory mem_range_self) hv
  rcases hq with hq|⟨a,b,z,e,t,rfl⟩
  · exact (hb.ne (h.finite_knot hm hq)).elim
  exact h.track_phase e hy (hw e.orbit (N.track_mem e)) (fun _ hq => .inr (h.finite_knot hm hq)) hv

theorem lower_phase (hS : Ribbon w.f w.r S) : 0 < w.phase := by
  obtain ⟨q,hq,hb,hv⟩ := h.rightward hS
  have hz' : 0 < q.2 := by
    rcases (hS.mem hq).2.eq_or_lt with he|he
    · simp [Z,Gain.Z,←he] at hb
    exact he
  have hy : ∀ q ∈ S, 0 < -(-1:ℝ)*y q := by
    intro q hq; simpa using (h.lower hS hq).1
  have hw (q : Space) (hq : q ∈ S) (ht : 0 < q.2) : w.Zone (Z q) :=
    .inr (neg_pos.mpr (div_neg_of_pos_of_neg ht (h.rot₂ hS hq)))
  rcases hS with ⟨z,_,hz,_,rfl⟩|⟨N,hm,rfl⟩
  · obtain ⟨t,rfl⟩ := hq
    exact h.period_phase hz (fun t => hy _ (mem_range_self t))
      (fun t => hw _ (mem_range_self t) (hz.interior t)) hv
  rcases hq with hq|⟨a,b,z,e,t,rfl⟩
  · exact (hz'.ne' (h.equatorial hm hq)).elim
  exact h.track_phase e hy (fun s => hw _ (N.track_mem e s) (e.orbit.height_pos hz' s))
    (fun _ hq => .inl (by simp [Z,Gain.Z,h.equatorial hm hq])) hv

end Chambers.Trine.Data.Roots
