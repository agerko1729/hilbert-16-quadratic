import SecLens261

/-! Radial inward speed is robust on the homogeneous
preimage of a guard, including at short radii. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel.AngleMap
open Chambers.Affine
variable {L : AngleMap} {f g : Coeff} {K : Set Plane} {p : Plane} {t : ℝ}

theorem chord (h : Guard f K) (hp : p∈L.disk K) (hn : p≠0) :
    ∃ v∈L.boundary K, ∃ s∈Ioc (0:ℝ) 1, p=s • v := by
  obtain ⟨v,hv,s,hs,he⟩ := h.chord hp (L.Rne hn)
  refine ⟨L.I v,?_,s,hs,?_⟩
  · change L.R (L.I v)∈rim K
    rwa [L.RI]
  rw [←L.inv_scale,←he,L.IR]

theorem pulls.ray (h : L.pulls g K) (hf : Guard f K) (hr : Rotor g) (hp : p ∈ L.boundary K)
    (ht : t ∈ Icc 0 1) : inwardRay g p t := by
  have hn := L.boundary_ne hf hp
  change L.R p∈rim K at hp
  rcases ht.1.eq_or_lt with rfl|hs
  · left; simpa [rayRate,initial] using (hr.rot _ hn).ne'
  by_cases he : wedge p (rayRate g p t)=0
  swap; exact .inl he
  right
  have hh : t • p ∈ L.disk K := by
    change L.R (t • p)∈closure (inner K)
    rw [L.scale]
    rcases ht.2.eq_or_lt with rfl|ht
    · simpa using Guard.rim_closure hp
    exact subset_closure (rim_inner hp ⟨hs.le,ht⟩)
  apply h _ hh (smul_ne_zero hs.ne' hn)
  rw [velocity_rate hr.base,smul_comm]
  exact congrArg (t • ·) (ratio_eq hn he)

theorem pulls.near (h : L.pulls g K) (hf : Guard f K) (hr : Rotor g) :
    ∀ᶠ G in 𝓝 g, vel G 0=0 → L.pulls G K := by
  have he : ∀ᶠ G in 𝓝 g, ∀ p ∈ L.boundary K ×ˢ Icc (0:ℝ) 1, inwardRay G p.1 p.2 := by
    apply ((L.compact hf.compact_rim).prod isCompact_Icc).eventually_forall_of_forall_eventually
    rintro ⟨p,t⟩ ⟨hp,ht⟩
    have hc : Continuous (fun w : Coeff × Plane × ℝ => rayRate w.1 w.2.1 w.2.2) := by
      unfold rayRate act jac hom;fun_prop
    have hv : Continuous (fun w : Coeff × Plane × ℝ => w.2.1) := continuous_snd.fst
    rcases h.ray hf hr hp ht with ha|ha
    · have h₁ : Continuous (fun w : Coeff × Plane × ℝ => wedge w.2.1 (rayRate w.1 w.2.1 w.2.2)) :=
        (hv.fst.mul hc.snd).sub (hv.snd.mul hc.fst)
      exact ((h₁.continuousAt (x:=(g,p,t))).eventually_ne ha).mono fun _ h => .inl h
    have h₂ := (ratio_cont (w:=rayRate g p t) (L.boundary_ne hf hp)).comp (f:=fun w : Coeff × Plane × ℝ => (w.2.1,rayRate w.1 w.2.1 w.2.2)) (x:=(g,p,t))
      ((hv.prodMk hc).continuousAt (x:=(g,p,t)))
    exact (h₂.eventually_lt continuousAt_const ha).mono fun _ h => .inr h
  filter_upwards [he] with G he hG q hq hn r hv
  obtain ⟨p,hp,t,ht,rfl⟩ := chord hf hq hn
  have hx := he (p,t) ⟨hp,ht.1.le,ht.2⟩
  rw [velocity_rate hG,smul_comm r t] at hv
  have hv' : rayRate G p t=r • p := smul_right_injective Plane ht.1.ne' hv
  change wedge p (rayRate G p t) ≠ 0 ∨ ratio p (rayRate G p t)<0 at hx
  rw [hv',ratio_scale (L.boundary_ne hf hp),wedge_scale₂,wedge_fixed,mul_zero] at hx
  exact hx.resolve_left fun hh => hh rfl

end Chambers.Wheel.AngleMap
