import GlideFrame261

/-! A centered radial sweep with each of its cuts and its
uncut directions witnessed on the original network. -/
open Set Filter Function
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Lift Rail
variable {f g : Coeff} {N : Network f} {p u : Plane} {M : Matrix2}
    (h : N.Pivot p) (hp : Pushes M u f g) (ho : act M p+u=0)
    (hs : 0 < determinant M*Network.sense f p)

structure Framed (g : Coeff) (K : Set Plane) (T : Set Space) : Prop extends Sweep g K where
  witness : ∀ q ∈ K, ∃ v ∈ T, 0 < v.2 ∧ affine v = q
  escape : ∀ v ≠ 0, ¬reaches K v → ∃ t > (0:ℝ), (t • v,0) ∈ T

include h hp ho hs in
theorem framed : ∃ K, Framed g K (extFrame M u '' N.support) := by
  let A := extFrame M u
  obtain ⟨a,ha⟩ := N.inhabit
  obtain ⟨S,hS⟩ := spherical_tracks (N.go a ha a ha)
  let Q := up ⁻¹' S
  let K := place M u '' Q
  have hc : IsClosed K := place_closed (hS.size.isClosed.preimage continuous_up) hp
  have ht : Rail.Trace N g A := trace_frame h hp ho hs
  have hf : Node.Focus (jac f p) := by rw [Node.Focus,trace_jac,determinant_jac]; exact h.focus
  have hr : Rotor g := rotor_push h.zero hf hp ho hs
  have hindex : 0 < det g 0 := by rw [←ho,(hp.eigenvalues _).2]; exact h.pos
  have hx (q : Space) (hw : 0 < q.2) : affine (A q) = place M u (affine q) := projected_frame q hw.ne'
  have hQ (q : Space) (hq : q ∈ S) (hw : 0 < q.2) : affine q ∈ Q := by
    change up (affine q) ∈ S
    rwa [up_affine (N.disk_mem (hS.sub hq)) hw]
  have hK (q : Plane) (hq : q ∈ K) : ∃ v ∈ S, 0 < v.2 ∧ affine (A v) = q := by
    obtain ⟨v,hv,rfl⟩ := hq
    exact ⟨up v,hv,up_pos _,by rw [hx _ (up_pos _),affine_up]⟩
  have hh (q : Plane) (hq : q ∈ K) : (0 < spin g q ∧ localArc g K q) ∨ vel g q = 0 ∧ det g q < 0 := by
    obtain ⟨v,hv,hw,rfl⟩ := hK _ hq
    have hw' : 0 < (A v).2 := hw
    by_cases he : v ∈ N.knots
    · exact .inr (((ht.vertex _ he).resolve_right fun hh => hw'.ne' hh.1).2)
    obtain ⟨i,j,z,e,hsub,t,rfl⟩ := hS.curve _ hv he
    left
    have h' := (ht.turns _ _ _ e).turns t
    change 0 < cross g (A (z t)) at h'
    rw [crossH hw'.ne'] at h'
    refine ⟨pos_of_mul_pos_right h' (pow_pos hw' 3).le,?_⟩
    rw [hx _ hw]
    have he' : localArc f Q (affine (z t)) := by
      apply (at_range e.orbit (e.orbit.height_pos hw) t).mono
      rintro _ ⟨s,rfl⟩
      exact hQ _ (hsub (mem_range_self _)) (e.orbit.height_pos hw s)
    exact he'.push hp
  have he (v : Plane) (hv : v ≠ 0) (hn : ¬ reaches K v) :
      (∃ t > (0:ℝ), (t • v,0) ∈ A '' N.support) ∧ 0 ≤ ang g v := by
    obtain ⟨q,hq,t,ht',he⟩ := hS.ray h (hp.inverse.act_ne hv)
    have hu : (A q).1 = t • v := by
      unfold A
      rw [frame_vector ho,he,act_scale,act_inv _ _ hp.nonsingular]
    rcases (N.disk_mem (hS.sub hq)).2.eq_or_lt with hz|hw
    swap
    · apply False.elim
      apply hn
      refine ⟨t/q.2,div_pos ht' hw,_,hQ _ hq hw,?_⟩
      rw [←hx _ hw]
      unfold affine
      rw [hu,show (A q).2 = q.2 from rfl]
      ext <;> simp <;> ring
    have hu' : A q = (t • v,0) := Prod.ext hu hz.symm
    refine ⟨⟨t,ht',_,hS.sub hq,hu'⟩,?_⟩
    have hv' : 0 ≤ cross g (A q) := by
      rcases hS.sub hq with hq|⟨i,j,z,e,s,rfl⟩
      · obtain ⟨he,_,ha⟩ := (ht.vertex _ hq).resolve_left fun hh => hh.1.ne' (show (A q).2 = 0 from hz.symm)
        rw [cross,he]
        exact ha.ge
      exact ((ht.turns _ _ _ e).turns s).le
    rw [hu',show cross g (t • v,0) = t^3*ang g v by simp [cross,ang,wedge,hom]; ring] at hv'
    exact nonneg_of_mul_nonneg_right hv' (pow_pos ht' _)
  refine ⟨K,⟨hr,hc,?_,fun q hq => (hh _ hq).imp_left And.left,?_,?_⟩,?_,fun v hv hn => (he v hv hn).1⟩
  · intro q hq hz; subst q
    rcases hh _ hq with ha|ha
    · exact spin_move ha.1 hr.base
    exact ha.2.not_gt hindex
  · exact fun q hq hv => ((hh _ hq).resolve_right fun ha => hv ha.1).2
  · intro v hv
    by_cases hn : reaches K v
    · exact .inl hn
    exact .inr (he v hv hn).2
  intro q hq
  obtain ⟨v,hv,hw,he⟩ := hK _ hq
  exact ⟨A v,mem_image_of_mem _ (hS.sub hv),hw,he⟩

end Chambers.Wheel