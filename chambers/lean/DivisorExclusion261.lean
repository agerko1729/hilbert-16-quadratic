import BeamDivisor261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Beam
open Chambers.Affine
variable {f : Coeff} {V : Plane → ℝ} {β : ℝ}

def sole (f : Coeff) :=
  ∀ p, vel f p = 0 → tr f p ^ 2 < 4*det f p → p = 0

theorem Test.no_orbit {y : ℝ → Space} {P : ℝ} (b : Test f V β) (hs : sole f) (hc : CW f 0)
    (L : ClosedOrbit f y P) : False := by
  obtain ⟨p,hmark,hp,hx,_⟩ := L.encloses
  have he := hs p hmark hp
  subst p
  obtain ⟨z,hz',hn,⟨T,hP,hper⟩,he⟩ := L.projects
  have hz : (field f).PeriodicOrbit (range z) := ⟨z,hz',hn,⟨T,hP,hper⟩,rfl⟩
  rw [←he] at hx
  have hd (t : ℝ) : HasDerivAt z (vel f (z t)) t := by
    rw [←field_eval]; exact hz' t
  let u := Network.sense f 0
  have hu : u < 0 := by simpa [u,Network.sense,jac] using hc.axes.2
  have ht (t : ℝ) : wedge (z t) (vel f (z t)) < 0 := by
    have h := Wheel.turns_on_orbit hz hmark hx (mem_range_self t)
    rw [sub_zero] at h
    exact neg_of_mul_pos_right h hu.le
  obtain ⟨v,hv,hv'⟩ := b.beam
  obtain ⟨B,hB⟩ := FourCycles.Frame.exists_frame v hv
  let D : FourCycles.Frame := ⟨-B.w,B.v,by
    have e := B.det
    simp only [FourCycles.wedge,Prod.fst_neg,Prod.snd_neg] at *
    linarith⟩
  obtain ⟨k,hk,a,ha⟩ := D.surrounds_ray hx 1 (by norm_num)
  have ha' : z a = k • v := by
    rw [ha]
    ext <;> simp [FourCycles.Frame.point,FourCycles.Frame.x,FourCycles.Frame.y,FourCycles.wedge,D,hB]
  have ho : star V (z a) := by
    intro s hs
    rw [ha',←mul_smul]
    exact hv' _ (mul_nonneg hs.1 hk.le)
  have hp (t : ℝ) : star V (z t) := by
    obtain ⟨s,hs,he⟩ := hper.exists_mem_Ioc hP t a
    rw [he]
    exact survives (b.smooth.differentiable one_ne_zero) b.cut b.initial hmark hc hd ht ho hs.1.le
  let F := fun t => u * Flux.flux (force f V β) 0 (z t - 0)
  have he : StrictMono F := by
    apply strictMono_of_deriv_pos
    intro t
    have hm : Flux.smooth (force f V β) 0 (z t - 0) := by
      rw [sub_zero]
      exact b.segment (hp t)
    have ha : FourCycles.wedge (vel f (z t)) (force f V β (z t)) = 0 := by
      simp [FourCycles.wedge,force]; ring
    have hh := (Flux.rate (hd t) hm ha).const_mul u
    change HasDerivAt F _ t at hh
    rw [hh.deriv,←mul_assoc]
    exact mul_pos (Wheel.turns_on_orbit hz hmark hx (mem_range_self t))
      (by rw [sub_zero]; exact b.positive (hp t) (fun he => hx.1 (he ▸ mem_range_self t)))
  have hr := he hP
  simp [F,show z T = z 0 by simpa using hper 0] at hr


theorem Test.no_circuit (b : Test f V β) (hs : sole f)
    (hi : ¬badInfinity f) (hz : SimpleZeros f) (hl : leadingTag f ≠ 2)
    (hp : ∀ q ∈ Zeros.saddles f, 0 < tr f q) (hd : 0 < det f 0) : ¬circuit f := by
  intro he
  obtain ⟨N⟩ := network_of_circuit he
  have ho := N.pivot_of_one hi hz hs
  have hw := N.interior hi hl
  have hk (p) (h : p ∈ N.knots) : V (affine p) < 0 := by
    have hv := hw _ (N.knot_mem h)
    obtain ⟨_,hf,ht⟩ := N.isSaddle h
    have ha := (finite_zero hv.ne' hf).2
    have ht' := (ht.resolve_right (fun he => hv.ne' he.1)).2
    have hm : affine p ≠ 0 := fun he => (he ▸ ht').not_gt hd
    have hh := b.strict _ hm
    rw [phi,ha,map_zero,mul_zero,add_zero] at hh
    exact neg_of_mul_neg_left hh (hp _ ⟨ha,ht'⟩).le
  have hf : N.Sided (V ∘ affine) := by
    have hd := b.smooth.differentiable one_ne_zero
    apply N.sided_of_up
    · exact fun _ h => (hd _).continuousAt.comp (Ridge.affine_cont (hw _ (N.knot_mem h)))
    · exact fun p h => (hk p h).ne
    · exact fun _ _ _ e t => (hd _).comp t (e.orbit.affine_rate (hw _ (N.track_mem e t)).ne').differentiableAt
    · intro p q z e t ht
      have hh := hw _ (N.track_mem e t)
      have h := (hd _).hasFDerivAt.comp_hasDerivAt t (e.orbit.affine_rate hh.ne')
      rw [Function.comp_assoc,h.deriv,map_smul,smul_eq_mul]
      exact mul_pos hh (b.cut _ ht)
  rcases hf with h|h
  · obtain ⟨p,hp⟩ := N.inhabit
    exact (hk p hp).not_gt (h _ (N.knot_mem hp))
  obtain ⟨v,hv,hr⟩ := b.beam
  obtain ⟨p,hp,t,ht,he⟩ := ho.ray hv
  have hs' : p.1 = t • v := by simpa [Sense.vector] using he
  have h' : affine p = (t / p.2) • v := by
    ext <;> simp [affine,hs'] <;> ring
  have hh := h p hp
  rw [comp_apply,h'] at hh
  exact hh.not_gt (hr _ (div_pos ht (hw _ hp)).le)

end Chambers.Beam
