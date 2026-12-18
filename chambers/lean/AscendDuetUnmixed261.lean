import AscendDuetBand261

/-! No orbit, neutral or hyperbolic, can coexist with a mixed
    connection on its side at a height in the closed dual band.
    First the cofactor forces expansion, then the inner return
    must contain a nonexpanding fixed point. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles Confinement Restoration One.Stable
open Bautin (model)
open Bautin.Sky (Flight)
variable {p : Params} {m : Plane} {x : ℝ} (h : Band p) (u : Flight p)

include h in
theorem Band.exponent (L : Loop p.field) (hy : ∀t,0<(L.z t).2)
    {a : ℝ} (ha : 0<u.span (L.z a)) :
    0<divergenceIntegral L := by
  have hq := h.left
  have hp : 0<share p := by unfold share;positivity
  let tr : ℝ → ℝ := fun t => p.field.trace (L.z t)
  have hc : Continuous tr := by
    have := L.continuous
    unfold tr Field.trace Poly.dx Poly.dy
    fun_prop
  let W t := Real.exp (-share p * ∫x in a..t,tr x)
  have hd (t) : HasDerivAt W (W t * (-share p*tr t)) t :=
    ((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_mul (-share p)).exp
  let F t := W t*u.span (L.z t)
  let D t := -W t*(L.z t).2*(Duets.extra u (L.z t).2*u.span (L.z t))
  have hw (t) : 0<W t := Real.exp_pos _
  have hk (t) : HasDerivAt F (D t) t := by
    apply ((hd t).mul (h.span_deriv u L t (hy t))).congr_deriv
    unfold D tr;ring
  have hv (t) (ht : 0<F t) : D t<0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (hw t)) (hy t))
      (mul_pos (h.extra u (hy t)) (pos_of_mul_pos_right ht (hw t).le))
  have he : F (a+L.T)=W (a+L.T)*u.span (L.z a) := by unfold F;rw [L.per]
  have hh := falls hk hv (lt_add_of_pos_right a L.pos) (he.symm ▸ mul_pos (hw _) ha)
  rw [he] at hh
  have hm := (mul_lt_mul_iff_left₀ ha).mp hh
  have hper : Function.Periodic tr L.T := fun t => congrArg p.field.trace (L.per t)
  have hu := hper.intervalIntegral_add_eq 0 a
  simp only [zero_add] at hu
  unfold W at hm
  rw [Real.exp_lt_exp,intervalIntegral.integral_same,mul_zero,←hu] at hm
  exact pos_of_mul_neg_right hm (neg_nonpos.mpr hp.le)


include h u in
theorem Band.up (v : Cross p m x) : 0<deriv (Confinement.delta p.field m) x := by
  obtain ⟨G,hg,hr⟩ := v.ray.orbit v.zero v.fix
  have he : launch m x∈G∩markRay m := hg.symm ▸ mem_singleton _
  have hm := periodic_inside hr.periodic (enclosed_good v.surrounds v.zero) (horiz p) he.1
  have hG := upper_orbit hr.periodic hm v.zero v.pos
  have ha := span_pos u v.pos v.zero
  obtain ⟨a,h₀,_,h₁⟩ := launches hr.periodic hm
  obtain ⟨L,e,_,hh⟩ := ChamberFlightConvergence.return_loop hr
  obtain ⟨t,hb⟩ : launch m (a false)∈range L.z := e.symm ▸ h₁ false
  have hv : 0<u.span (L.z t) := by
    rw [hb,show u.span (launch m (a false))=u.span m-a false*m.2 by simp [Flight.span,launch];ring]
    exact sub_pos.mpr ((mul_neg_of_neg_of_pos h₀ v.pos).trans ha)
  rw [delta_eq v.ray v.zero,sub_pos,hh,←Real.exp_zero,Real.exp_lt_exp]
  exact h.exponent u L (fun t => hG (e ▸ mem_range_self t)) hv

theorem source_falling (v : Cross p m x) (ht : 0<p.field.trace m) : Falling p m := by
  obtain ⟨L,R,hL,hl,hr,hleft,_,hret⟩ := window v ht v.ray.pos le_rfl
  have hu : ∀ y∈Icc L x, HasRay p.field m y := fun y hy => hret y ⟨hL.trans_le hy.1,hy.2.trans hr.le⟩
  have hf : ∀ y∈Icc L x, AnalyticAt ℝ (Confinement.delta p.field m) y := fun y hy =>
    ((hu y hy).regular v.zero).1.sub analyticAt_id
  have hc : Confinement.delta p.field m x=0 := sub_eq_zero.mpr v.fix
  obtain ⟨y,hy,hz,hd⟩ := find_cross false hl hf ⟨hleft.le,hc.le⟩
  exact ⟨y,⟨v.zero,v.pos,hu y hy,sub_eq_zero.mp hz⟩,hd⟩

include h in
theorem Band.excludes (v : Cross p m x) : ¬Nonempty (Flight p) := by
  rintro ⟨u⟩
  obtain ⟨y,w,hd⟩ := source_falling v (h.hot u v.pos v.zero)
  exact (h.up u w).not_ge hd

include h in
theorem Band.occupied (hm : m∈p.field.marks) (hy : 0<m.2) : ¬Nonempty (Flight p) := by
  obtain ⟨G,hG⟩ := hm
  obtain ⟨x,hx⟩ := crossed hG.2.1 hy hG.1.1 hG.2.2
  exact h.excludes hx

include h in
theorem Band.sink (hm : p.field.eval m=0) (hy : 0<m.2) (ht : p.field.trace m≤0) :
    ¬Nonempty (Flight p) := by rintro ⟨u⟩;exact (h.hot u hy hm).not_ge ht

end Chambers.Ascend.Duets
