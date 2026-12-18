import GlideLimit261

/-! Strict propagation across vertices at infinity. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel.Rail
open Chambers.Affine
variable {g : Coeff} {q : Space} {z : ℝ → Space} {e : ℝ} (r : Rail g)

def Vertex (g : Coeff) (q : Space) :=
  (0 < q.2 ∧ vel g (affine q) = 0 ∧ det g (affine q) < 0) ∨
  (q.2 = 0 ∧ q.1 ≠ 0 ∧ ang g q.1 = 0)

theorem pole (hg : LeadingRegular g) (hx : q.2 = 0) (hn : q.1 ≠ 0) (hv : ang g q.1 = 0) :
    q.1.1 ≠ 0 ∧ r.H q ≠ 0 := by
  change q.1.1*(hom g q.1 0).2-q.1.2*(hom g q.1 0).1 = 0 at hv
  have hh := r.hfield q
  rw [hx] at hh
  have hp : q.1.1 ≠ 0 := by
    intro he
    have hy : q.1.2 ≠ 0 := fun h => hn (Prod.ext he h)
    have he' : r.H q = -(r.m*q.1.2) := by simp [H,he,hx]
    rw [hh,he',he,zero_mul,zero_sub,neg_eq_zero] at hv
    exact mul_ne_zero hy (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr r.scale.ne') hy)
      (neg_ne_zero.mpr (mul_ne_zero r.skew hy))) hv
  refine ⟨hp,fun hl => ?_⟩
  rw [hl,mul_zero] at hh
  rw [hh,mul_zero,sub_zero] at hv
  exact hg _ hn (Prod.ext hh ((mul_eq_zero.mp hv).resolve_left hp))

theorem endpoint (hg : LeadingRegular g) (hr : Rotor g) (h : Glide g e z)
    (ha : Vertex g q) (ht : Tendsto z atTop (𝓝 q)) {t : ℝ} (hb : z t ∈ r.Bad e) : q ∈ r.Bad e := by
  have he := (eventually_ge_atTop t).mono fun _ hu => r.persists h hb hu
  rcases ha with ⟨hw,hz,hd⟩|⟨hw,hn,hp⟩
  · exact (r.not_finite hr h ht he hw hz hd).elim
  obtain ⟨hx,hl⟩ := r.pole hg hw hn hp
  have hc : Continuous (fun q : Space => e*r.m*q.1.1) := by fun_prop
  have h₁ : 0 ≤ e*r.m*q.1.1 := ge_of_tendsto ((hc.tendsto _).comp ht) (he.mono fun _ hh => hh.1.le)
  have h₂ : r.H q ≤ 0 := le_of_tendsto ((r.cH.tendsto _).comp ht) (he.mono fun _ hh => hh.2.le)
  exact ⟨h₁.lt_of_ne' (mul_ne_zero (mul_ne_zero h.ne r.skew) hx),h₂.lt_of_ne hl⟩

theorem begins (h : Glide g e z) (ht : Tendsto z atBot (𝓝 q)) (hb : q ∈ r.Bad e) (t : ℝ) :
    z t ∈ r.Bad e := by
  obtain ⟨s,hs,he⟩ := ((eventually_le_atBot t).and (ht.eventually ((r.open_bad e).mem_nhds hb))).exists
  exact r.persists h he hs

def J (q : Space) := -q.1.2/(r.m*q.1.2-q.1.1)

theorem denJ (hw : 0 ≤ q.2) (hh : r.H q < 0) : 0 < r.m*q.1.2-q.1.1 := by
  unfold H at hh; linarith only [hh,mul_nonneg r.width.le hw]

theorem contJ (hw : 0 ≤ q.2) (hh : r.H q < 0) : ContinuousAt r.J q := by
  have hn := (r.denJ hw hh).ne'
  unfold J; fun_prop (disch := exact hn)

theorem increasingJ (h : Glide g 1 z) (hw : ∀ t, 0 ≤ (z t).2) (hb : ∀ t, r.H (z t) < 0) :
    StrictMono (r.J ∘ z) := by
  apply strictMono_of_deriv_pos
  intro t
  obtain ⟨s,hs⟩ := h.rate t
  have hn := r.denJ (hw t) (hb t)
  have hd : HasDerivAt (r.J ∘ z) (cross g (z t)/(r.m*(z t).1.2-(z t).1.1)^2) t := by
    refine ((dy hs).neg.div (((dy hs).const_mul r.m).sub (dx hs)) hn.ne').congr_deriv ?_
    simp [cross,wedge]; ring
  rw [hd.deriv]
  exact div_pos (h.turns t) (sq_pos_of_pos hn)

end Chambers.Wheel.Rail