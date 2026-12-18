import FourCycles.SaddleFlight

/-! The measured opposite graph. Adapted from the accompanying
manuscript's ChamberMixed. Only four profile coordinates enter
the level tests. -/
open Set Filter FourCycles
open scoped Topology
namespace BautinMixed
noncomputable section

structure Profile where
  q : ℝ
  A : ℝ
  ρ : ℝ
  S : ℝ
  q_pos : 0<q
  q_lt : q<1
  A_pos : 0<A
  ρ_pos : 0<ρ
  S_pos : 0<S

def Wall (a : Profile) (B : ℝ) : Prop :=
  1/2 ≤ B ∧ B ≤ 1 ∧
   (B*a.ρ*a.S ≤ (1+3*a.q)/(1+a.q)*a.A ∨ B*(a.S-a.ρ) ≤ 2*(1-a.A))

def J (a : Profile) := (1+3*a.q)/(1+a.q)

/-- Numerator and denominator on the opposite mixed graph. -/
def E (a : Profile) (b x f : ℝ) :=
  (f-1)*(b-(1-b)*f)*x^2 +
  (b*(a.S-a.ρ)-2*(1-a.A)*f)*x + b*a.ρ*a.S - a.A*J a*f

def D (a : Profile) (b x f : ℝ) :=
  (a.q+(1-b)*f)*x^2 + (1-a.q)*(1-a.A)*x + (1-a.q)*a.q*a.A/(1+a.q)

/-- Measured hypotheses for one opposite separatrix graph. -/
structure Arc (a : Profile) (b : ℝ) (f : ℝ → ℝ) : Prop where
  bot : 1/2 < b
  top : b < 1
  left : Tendsto f (𝓝[>] 0) (𝓝 (b*a.ρ*a.S/(a.A*J a)))
  right : Tendsto f atTop (𝓝 1)
  positive : ∀ x, 0 < x → 0 < D a b x (f x)
  eq : ∀ x, 0 < x → HasDerivAt f ((1-a.q)*E a b x (f x)/(x*D a b x (f x))) x

/-- A nearby constant level bars any visit from above to below. -/
theorem Arc.wall {a : Profile} {b : ℝ} {f : ℝ → ℝ} (h : Arc a b f) :
    Wall a b := by
  refine ⟨h.bot.le,h.top.le,?_⟩
  by_contra! H
  have hJ : 0 < J a := by
    have := a.q_pos
    unfold J
    positivity
  have hp := mul_pos a.A_pos hJ
  have h₁ : a.A * J a * 1 < b*a.ρ*a.S := by
    simp only [mul_one,J,mul_comm a.A]
    exact H.1
  have h₂ : 2*(1-a.A)*1 < b*(a.S-a.ρ) := by simpa using H.2
  have h₃ : (1-b)*1 < b := by linarith only [h.bot]
  have hb : ∀ᶠ z : ℝ in 𝓝[>] (1:ℝ), 1 < z ∧
      a.A*J a*z < b*a.ρ*a.S ∧ 2*(1-a.A)*z < b*(a.S-a.ρ) ∧ (1-b)*z < b := by
    have hh (u v : ℝ) (he : u*1 < v) : ∀ᶠ z : ℝ in 𝓝[>] (1:ℝ), u*z < v :=
      ((continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const he).filter_mono
        nhdsWithin_le_nhds
    exact (eventually_mem_nhdsWithin.and ((hh _ _ h₁).and ((hh _ _ h₂).and (hh _ _ h₃))))
  obtain ⟨z,hz,ha,hc,hd⟩ := hb.exists
  have ht : z < b*a.ρ*a.S/(a.A*J a) := (lt_div_iff₀ hp).mpr (by linarith only [ha])
  obtain ⟨s,hs,hs'⟩ := (eventually_mem_nhdsWithin.and (h.left.eventually (eventually_gt_nhds ht))).exists
  change 0 < s at hs
  obtain ⟨u,hu,hu'⟩ := ((eventually_gt_atTop s).and (h.right.eventually (eventually_lt_nhds hz))).exists
  have he (x : ℝ) (hx : x ∈ Icc s u) := (h.eq x (hs.trans_le hx.1)).sub_const z
  have hinc := Excursion.upcross hu (fun x hx => (he x hx).differentiableAt) (by
    intro x hx heq
    rw [(he x hx).deriv]
    have hh := hs.trans_le hx.1
    have hE : 0 < E a b x (f x) := by
      rw [sub_eq_zero.mp heq]
      unfold E
      have h₄ := mul_pos (mul_pos (sub_pos.mpr hz) (sub_pos.mpr hd)) (sq_pos_of_pos hh)
      have h₅ := mul_pos (sub_pos.mpr hc) hh
      linarith only [ha,h₄,h₅]
    exact div_pos (mul_pos (sub_pos.mpr a.q_lt) hE) (mul_pos hh (h.positive _ hh)))
    (sub_nonneg.mpr hs'.le)
  exact hu'.not_ge (sub_pos.mp hinc).le

end
end BautinMixed
