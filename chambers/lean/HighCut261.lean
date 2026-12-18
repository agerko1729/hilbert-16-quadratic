import HighCandidate261

/-! A strict crossing condition need only hold on the
compactified support before being propagated to its star. -/
open Set
noncomputable section
namespace Chambers.Chart.Pair
open Chambers.Affine Wheel Lift
variable {f : Coeff} {a b c : ℝ} {p : Plane} {K : Set Plane} {S : Set Space}

theorem side_rate (z : ℝ → Space) (h : Trajectory f z) (t : ℝ) :
    HasDerivAt (side a b c ∘ z) (side a b c (compact f (z t))) t :=
  (((Lyap.Xrate (h.ode t)).const_mul a).add ((Lyap.Yrate (h.ode t)).const_mul b)).add
    ((Lyap.Wrate (h.ode t)).const_mul c)

theorem Candidate.link (h : Candidate f p K S)
    (hc : ∀ q ∈ S, Wheel.side a b c q = 0 → 0 < Wheel.side a b c (compact f q)) :
    ∀ q ∈ S, ∀ r ∈ S, 0 < Wheel.side a b c q*Wheel.side a b c r := by
  let L := Wheel.side a b c
  rcases h.witness with ⟨z,T,hz,hp,rfl⟩|⟨N,hN,rfl⟩
  · have ht (u v : ℝ) (hu : 0 ≤ L (z u)) : 0 < L (z v) := by
      obtain ⟨d,hd,he⟩ := hz.periodic.exists_mem_Ioc hz.pos v u
      rw [he]
      have hr (x) : HasDerivAt (L ∘ z) (L (compact f (z x))) x := side_rate z hz.toTrajectory x
      exact FourCycles.Excursion.upcross (f:=L ∘ z) hd.1
        (fun x _ => (hr x).differentiableAt)
        (fun x _ hx => by rw [(hr x).deriv];exact hc _ (mem_range_self x) hx) hu
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    rcases lt_or_ge (L (z x)) 0 with hh|hh
    · exact mul_pos_of_neg_of_neg hh (lt_of_not_ge (fun hb => hh.not_ge (ht y x hb).le))
    exact mul_pos (ht x x hh) (ht x y hh)
  have hh : N.Sided L := by
    apply N.sided_of_up (L:=L) (fun _ _ => (show Continuous L by unfold L Wheel.side;fun_prop).continuousAt)
    · intro v hv he
      have := hc _ (N.knot_mem hv) he
      simp [(N.isSaddle hv).2.1,Wheel.side] at this
    · exact fun _ _ _ e t => (side_rate _ e.orbit t).differentiableAt
    intro i j z e t he
    have hr : HasDerivAt (L ∘ z) (L (compact f (z t))) t := side_rate z e.orbit t
    rw [hr.deriv];exact hc _ (N.track_mem e t) he
  intro q hq r hr
  rcases hh with hh|hh
  · exact mul_pos (hh _ hq) (hh _ hr)
  exact mul_pos_of_neg_of_neg (hh _ hq) (hh _ hr)

theorem Candidate.cross (h : Candidate f p K S) (ha : a ≠ 0)
    (hc : ∀ q ∈ S, Wheel.side a b c q = 0 → 0 < Wheel.side a b c (compact f q)) :
    ∀ q ∈ S, 0 < Wheel.side a b c (p,1)*Wheel.side a b c q := by
  intro q hq
  let v : Plane := (-b,a)
  have hv : v ≠ 0 := fun hv => ha (congrArg Prod.snd hv)
  rcases h.span.rays v hv with ⟨r,hr,he⟩|⟨r,hr,he⟩
  · let w := p+r • v
    have hu := h.link hc _ (h.span.sub w he) q hq
    have hw := up_pos w
    have hp := affine_up w
    have h₁ := (div_eq_iff hw.ne').mp (show (up w).1.1/(up w).2 = w.1 from congrArg Prod.fst hp)
    have h₂ := (div_eq_iff hw.ne').mp (show (up w).1.2/(up w).2 = w.2 from congrArg Prod.snd hp)
    have hk : Wheel.side a b c (up w) = (up w).2*Wheel.side a b c (p,1) := by
      unfold Wheel.side;rw [h₁,h₂]
      simp [w,v];ring
    rw [hk,mul_assoc] at hu
    exact pos_of_mul_pos_right hu hw.le
  have hu := h.link hc _ he q hq
  have hz : Wheel.side a b c (r • v,0) = 0 := by simp [Wheel.side,v];ring
  rw [hz,zero_mul] at hu
  exact (lt_irrefl _ hu).elim

theorem Candidate.disk (h : Candidate f p K S) : S ⊆ Chambers.disk := by
  rcases h.witness with ⟨z,T,hz,hp,rfl⟩|⟨N,hN,rfl⟩
  · rintro _ ⟨t,rfl⟩;exact hz.mem t
  exact fun _ hq => N.disk_mem hq

end Chambers.Chart.Pair
