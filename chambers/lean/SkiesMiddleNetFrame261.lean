import SkiesMiddleBound261

/-! An affine change of coordinates carries all of a network's
tracks, with the compactification clock rescaled. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Projective
variable {f g : Coeff} {p : Plane} {M : Matrix2} {u : Plane}

def liftMap (M : Matrix2) (u : Plane) := project (extFrame M u)
def liftNet (ha : Pushes M u f g) (N : Network f) : Network g where
  knots := liftMap M u '' N.knots
  inhabit := N.inhabit.image _
  go := by
    rintro _ ⟨a,ha',rfl⟩ _ ⟨b,hb,rfl⟩
    exact Relation.TransGen.lift (liftMap M u)
      (fun x y h=>⟨⟨x,h.1,rfl⟩,⟨y,h.2.1,rfl⟩,ha.orbital.carry_edge h.2.2⟩) _ _ (N.go _ ha' _ hb)

theorem lift_support (ha : Pushes M u f g) (N : Network f) {x : Space}
    (hx : x∈N.support) : liftMap M u x∈(liftNet ha N).support := by
  rcases hx with hx|⟨a,b,z,hz,t,rfl⟩
  · exact .inl ⟨x,hx,rfl⟩
  have h := ha.orbital
  let s := h.speed hz.orbit
  let B := liftMap M u
  have hp : (liftNet ha N).Track (B a) (B b) ((B ∘ z) ∘ s.iso.symm) :=
    ⟨⟨h.motion hz.orbit s,
      ((h.sm _ (N.isSaddle hz.left).1).continuousAt.tendsto.comp hz.start).comp s.iso.symm.tendsto_atBot,
      ((h.sm _ (N.isSaddle hz.right).1).continuousAt.tendsto.comp hz.stop).comp s.iso.symm.tendsto_atTop⟩,
      ⟨a,hz.left,rfl⟩,⟨b,hz.right,rfl⟩⟩
  exact .inr ⟨_,_,_,hp,s.iso t,by simp [B]⟩

theorem lift_line (M : Matrix2) (u p v : Plane) (z : Space) :
    Network.line (act M p+u) (act M v) (liftMap M u z) =
    (rate (extFrame M u) z)⁻¹ * determinant M * Network.line p v z := by
  simp [Network.line,liftMap,project,ext_apply,act,determinant,wedge];ring

theorem lift_match (ha : Pushes M u f g) {N : Network f}
    {q : Plane} (hp : N.Pivot p) (hq : (liftNet ha N).Pivot q) : act M p+u=q := by
  by_contra hn
  obtain ⟨v,hv⟩ := hq.others _ (by rw [ha.forward,hp.zero,act_zero])
    (by rw [(ha.eigenvalues _).2];exact hp.pos.le) hn
  have hk (x : Space) (hx : x∈N.support) : Network.line p (act (inv M) v) x≠0 := by
    intro he
    have hh := lift_line M u p (act (inv M) v) x
    rw [act_inv _ _ ha.nonsingular,he,mul_zero] at hh
    have h' := lift_support ha N hx
    exact hv.elim (fun h=>(h _ h').ne' hh) (fun h=>(h _ h').ne hh)
  have he : act (inv M) v≠0 := by
    obtain ⟨x,hx⟩ := N.inhabit
    intro he
    exact hk x (N.knot_mem hx) (by rw [he];simp [Network.line,wedge])
  obtain ⟨x,hx,t,_,he⟩ := hp.ray he
  apply hk x hx
  change wedge _ (Sense.vector p x)=0
  rw [he];simp [wedge];ring

def Control (f : Coeff) (p : Plane) : Prop :=
  ∀N : Network f,N.Pivot p ∧ ∀z∈N.knots,z.2=0

theorem Control.pull (hc : Control g (act M p+u)) (ha : Pushes M u f g)
    (hi : ¬badInfinity f) (hs : SimpleZeros f) (hg : angularTag f=3) : Control f p := by
  intro N
  obtain ⟨q,hq⟩ := N.pivot_of_three hi hs hg
  obtain ⟨hp,hz⟩ := hc (liftNet ha N)
  have h := congrArg (act (inv M)) (add_right_cancel (lift_match ha hq hp))
  simp only [inv_act _ _ ha.nonsingular] at h
  refine ⟨h ▸ hq,fun z hx=>?_⟩
  have he := hz _ ⟨z,hx,rfl⟩
  change (rate (extFrame M u) z)⁻¹*z.2=0 at he
  exact (mul_eq_zero.mp he).resolve_left (inv_ne_zero
    (rate_pos (ext_left M u ha.nonsingular).injective (disk_ne (N.isSaddle hx).1)).ne')

theorem Control.unrev (hc : Control (-f) p) : Control f p := by
  intro N
  obtain ⟨h,hz⟩ := hc (reversed N)
  refine ⟨⟨by simpa [Node.neg_vel] using h.zero,
     by simpa [Node.neg_tr,Node.neg_det] using h.focus,?_,?_⟩,hz⟩
  · unfold Network.Uncut Network.Sided;rw [←reversed_support N];exact h.uncut
  intro a ha hd hn
  unfold Network.Sided;rw [←reversed_support N]
  exact h.others a (by rw [Node.neg_vel,ha,neg_zero]) (by rw [Node.neg_det];exact hd) hn

end Chambers.Skies.Median