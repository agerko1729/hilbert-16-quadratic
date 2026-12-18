import PivotLevel261

/-! Two uncut foci force every radial direction not occupied by a
boundary saddle to be parallel to two distinct finite saddle zeros. -/
open Set Filter
noncomputable section
namespace Chambers.Network
open Chambers.Affine Chambers.Sense
variable {f : Coeff} {N : Network f} {a p q v : Plane}

def Away (N : Network f) (v : Plane) : Prop :=
  ∀ u ∈ N.support, u.2 = 0 → wedge v u.1 ≠ 0

theorem away_node (N : Network f) (hv : v ≠ 0) (ha : ang f v = 0)
    (ht : turn f v*radial f (v,0) ≤ 0) : N.Away v := by
  intro q hq hw hh
  obtain ⟨s,hs⟩ := Equator.proportional hv hh
  rcases hq with hq|⟨_,_,z,e,t,rfl⟩
  · have he : q = (s • v,0) := Prod.ext hs hw
    have h := (Equator.data (he ▸ N.isSaddle hq)).2.2.2
    rw [turn_scale,radial_scale] at h
    nlinarith only [h,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (s^3)) ht]
  have h := (e.orbit.boundary_rate _ hw).2
  have he : wedge (z t).1 v = 0 := by unfold wedge at *; linarith only [hh]
  rw [Equator.scalar_zero hv ha he] at h
  norm_num at h

theorem force_endpoints (hv : v ≠ 0) (ha : ang f v = 0) (hr : K f a v = 0)
    (hw : N.Away v) (hc : ¬N.Sided (line a v)) :
    wedge v (vel f a) = 0 ∧
      ∃ r ∈ Zeros.saddles f, ∃ s ∈ Zeros.saddles f, r ≠ s ∧ wedge v (r-a) = 0 ∧ wedge v (s-a) = 0 := by
  let M : Matrix2 := ((v.1,-v.2),(v.2,v.1))
  have hm : determinant M = Affine.sq v := by simp [M,determinant,wedge,Affine.sq]; ring
  have hh := (sq_pos hv).ne'
  let u := -act M a
  let k := change M u f
  have ht : Pushes M u f k := change_spec _ _ _ (hm.trans_ne hh)
  have hy (q : Plane) : (act M q).2 = wedge v q := by simp [act,M,wedge]; ring
  have hk (s : ℝ) : (vel k (s,0)).2 = wedge v (vel f a) := by
    let t := s / Affine.sq v
    have hw : act M v = (Affine.sq v,0) := by ext <;> simp [act,M,Affine.sq] <;> ring
    have hi : act M (a+t • v)+u = (s,0) := by
      rw [act_add,act_scale,hw]
      ext <;> simp [u,t,hh]
    rw [←hi,ht.forward,hy,constant ha hr]
  have he₀ : k 6 = wedge v (vel f a) := by simpa [vel,hom] using hk 0
  have he₁ := hk 1
  have he₂ := hk (-1)
  simp [vel,hom] at he₁ he₂
  have h₁ : k 7 = 0 := by linarith only [he₁,he₂]
  have h₂ : k 9 = 0 := by
    have he := hk 0
    simp [vel,hom] at he
    linarith only [he,he₁,he₂]
  have hu (q : Space) : (high M u q).2 = line a v q := by
    simp [high,u,act,M,line,wedge]; ring
  have hf (q : Space) (hq : q ∈ N.support) (hl : (high M u q).2 = 0) : q.2 ≠ 0 := by
    intro h
    apply hw _ hq h
    simpa [hu,line,h] using hl
  have hcut : ¬N.Sided (fun q => (high M u q).2) := by simpa only [hu] using hc
  have h₀ : k 6 = 0 := by
    by_contra hn
    exact hcut ((N.sky ht).level_constant h₁ h₂ hf hn)
  obtain ⟨r,hr,s,hs,he,hg,hn⟩ := (N.sky ht).two_ends h₁ h₂ hf h₀ hcut
  have hwr := hf _ (N.knot_mem hr) he
  have hws := hf _ (N.knot_mem hs) hg
  have hi (q : Space) (hq : q ∈ N.knots) (h : q.2 ≠ 0) : affine q ∈ Zeros.saddles f :=
    ⟨(finite_zero h (N.isSaddle hq).2.1).2,((N.isSaddle hq).2.2.resolve_right fun he => h he.1).2⟩
  refine ⟨he₀.symm.trans h₀,affine r,hi _ hr hwr,affine s,hi _ hs hws,?_,?_⟩
  · intro h
    exact hn (by rw [low_eq _ _ hwr,low_eq _ _ hws,h])
  rw [hu,finite_line a v hwr] at he
  rw [hu,finite_line a v hws] at hg
  exact ⟨(mul_eq_zero.mp he).resolve_left hwr,(mul_eq_zero.mp hg).resolve_left hws⟩

theorem force_pair (hv : v ≠ 0) (ha : ang f v = 0) (hr : K f a v = 0)
    (hw : N.Away v) (hc : ¬N.Sided (line a v)) :
    wedge v (vel f a) = 0 ∧
      ∃ r ∈ Zeros.saddles f, ∃ s ∈ Zeros.saddles f, r ≠ s ∧ wedge v (r-s) = 0 := by
  obtain ⟨hh,r,hr,s,hs,hne,h₁,h₂⟩ := force_endpoints hv ha hr hw hc
  refine ⟨hh,r,hr,s,hs,hne,?_⟩
  simp only [wedge,Prod.fst_sub,Prod.snd_sub] at *
  linarith only [h₁,h₂]

theorem double_cut (hp : vel f p = 0) (hq : vel f q = 0) (hn : q ≠ p)
    (h₁ : tr f p^2 < 4*det f p) (h₂ : tr f q^2 < 4*det f q)
    (hc : N.Uncut p) (hd : N.Uncut q) (hv : v ≠ 0) (ha : ang f v = 0) (hw : N.Away v) :
    (∃ a, ∀ t : ℝ, wedge v (vel f (a+t • v)) = 0) ∧
    ∃ r ∈ Zeros.saddles f, ∃ s ∈ Zeros.saddles f, r ≠ s ∧ wedge v (r-s) = 0 := by
  obtain ⟨a,hr,hk⟩ := separator hv ha (contrast hp hq hn hv h₁ h₂)
  obtain ⟨ht,hs⟩ := force_pair hv ha hr hw (no_side hc hd hk)
  exact ⟨⟨a,fun t => (constant ha hr t).trans ht⟩,hs⟩

end Chambers.Network