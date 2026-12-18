import PoleConnection261

/-! Dichotomy for the directed saddle networks of regular quadratic
fields. A finite circuit or any three-direction circuit has a single
angular pivot. In the remaining case there are two antipodal saddle
vertices and all moving affine points lie on one invariant line. -/
open Set Filter
noncomputable section
namespace Chambers.Network
open Chambers.Affine Chambers.Sense
variable {f : Coeff} {N : Network f} {v a p q : Plane}

structure Antipodal (N : Network f) (p q a v : Plane) : Prop where
  leading : leadingTag f = 2
  count : angularTag f = 1
  distinct : q ≠ p
  pair : zeros f = {p,q}
  first : tr f p^2 < 4*det f p
  second : tr f q^2 < 4*det f q
  unit : Affine.sq v = 1
  radial : ang f v = 0
  ends : N.knots = {(v,0),(-v,0)}
  separates : wedge v (p-a)*wedge v (q-a) < 0
  invariant : ∀ t : ℝ, wedge v (vel f (a+t • v)) = 0
  line_only : ∀ r ∈ N.support, 0 < r.2 → wedge v (affine r-a) = 0

theorem antipodal (hi : ¬badInfinity f) (hs : SimpleZeros f) (ht : angularTag f = 1)
    (hN : ¬N.Interior) : ∃ p q a v, N.Antipodal p q a v := by
  obtain ⟨v,hv,hv'⟩ := poles hi ht hN
  obtain ⟨hv₁,hv₂,hv₃,_⟩ := Equator.data (N.isSaddle hv)
  obtain ⟨p,q,hn,hpair,hp,hq⟩ := polar_zeros hi hs ht hN
  have hp' : p ∈ zeros f := by rw [hpair]; simp
  have hq' : q ∈ zeros f := by rw [hpair]; simp
  have hl : leadingTag f = 2 := by by_contra h; exact hN (N.interior hi h)
  have hend : N.knots = {(v,0),(-v,0)} := by
    apply Subset.antisymm _ (insert_subset hv (singleton_subset_iff.mpr hv'))
    rintro ⟨w,t⟩ h
    have hsad := N.isSaddle h
    have he : t = 0 := by
      rcases hsad.2.2 with he|he
      swap; exact he.1
      have hh : affine (w,t) ∈ zeros f := (finite_zero he.1.ne' hsad.2.1).2
      rw [hpair] at hh
      rcases hh with hh|hh
      · rw [hh] at he
        nlinarith only [he.2,hp,sq_nonneg (tr f p)]
      rw [mem_singleton_iff.mp hh] at he
      nlinarith only [he.2,hq,sq_nonneg (tr f q)]
    subst t
    obtain ⟨h₁,_,h₂,_⟩ := Equator.data hsad
    rcases Equator.antipodal hv₁ h₁ (Equator.radial_unique hi ht hv₃ h₂) with hh|hh
    · rw [hh]; simp
    rw [hh]; simp
  obtain ⟨a,ha,ha'⟩ := separator hv₂ hv₃ (contrast hp' hq' hn hv₂ hp hq)
  let M : Matrix2 := ((v.1,-v.2),(v.2,v.1))
  have hm : determinant M = Affine.sq v := by simp [M,determinant,wedge,Affine.sq]; ring
  let u := -act M a
  let g := change M u f
  have hc : Pushes M u f g := change_spec _ _ _ (hm.trans_ne (sq_pos hv₂).ne')
  have hy (q : Plane) : (act M q).2 = wedge v q := by simp [act,M,wedge]; ring
  have hk (s : ℝ) : (vel g (s,0)).2 = wedge v (vel f a) := by
    have hw : act M v = (Affine.sq v,0) := by ext <;> simp [act,M,Affine.sq] <;> ring
    have hi : act M (a+s • v)+u = (s,0) := by
      rw [act_add,act_scale,hw,hv₁]
      ext <;> simp [u]
    rw [←hi,hc.forward,hy,constant hv₃ ha]
  have he₀ : g 6 = wedge v (vel f a) := by simpa [vel,hom] using hk 0
  have he₁ := hk 1
  have he₂ := hk (-1)
  have he₃ := hk 0
  simp [vel,hom] at he₁ he₂ he₃
  have h₁ : g 7 = 0 := by linarith only [he₁,he₂]
  have h₂ : g 9 = 0 := by linarith only [he₁,he₂,he₃]
  have hu (q : Space) : (high M u q).2 = line a v q := by
    simp [high,u,act,M,line,wedge]; ring
  have he (q : Space) (hq : q ∈ N.knots) : q.2 = 0 ∧ (high M u q).2 = 0 := by
    rw [hend] at hq
    rw [hu]
    rcases hq with h|h
    · rw [h]; simp [line,wedge]; ring
    rw [mem_singleton_iff.mp h]; simp [line,wedge]; ring
  obtain ⟨i,j,z,e,hw⟩ := N.inner_link
  have h₀ := ((N.sky hc).pole_force h₁ h₂ he e hw).1
  refine ⟨p,q,a,v,hl,ht,hn,hpair,hp,hq,hv₁,hv₃,hend,ha',?_,?_⟩
  · intro t
    rw [constant hv₃ ha t,←he₀,h₀]
  rintro r (hr|⟨i,j,z,e,t,rfl⟩) hpos
  · exact (hpos.ne' (he r hr).1).elim
  have hh := ((N.sky hc).pole_force h₁ h₂ he e (e.orbit.height_pos hpos)).2 t
  rw [hu,finite_line _ _ hpos.ne'] at hh
  exact (mul_eq_zero.mp hh).resolve_left hpos.ne'

theorem dichotomy (N : Network f) (hi : ¬badInfinity f) (hs : SimpleZeros f)
    (hw : WeakUnique f) : (∃ p, N.Pivot p) ∨ ∃ p q a v, N.Antipodal p q a v := by
  rcases angularTag_cases f with ht|ht
  · by_cases hN : N.Interior
    · exact .inl (N.pivot_finite hi hs hw hN)
    exact .inr (antipodal hi hs ht hN)
  exact .inl (N.pivot_of_three hi hs ht)

theorem dichotomy_regular (N : Network f) (hi : ¬badInfinity f) (hf : ¬badFinite f) :
    (∃ p, N.Pivot p) ∨ ∃ p q a v, N.Antipodal p q a v := by
  apply N.dichotomy hi (fun p hp hd => hf ⟨p,hp,.inl hd⟩)
  rintro p ⟨hp,hd,ht⟩
  exact (hf ⟨p,hp,.inr ⟨hd,ht⟩⟩).elim

end Chambers.Network