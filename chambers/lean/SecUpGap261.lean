import SecUpMove261

/-! Off-axis stationary points in the radial motion
correspond to slopes where the radial gap vanishes.
The weak gap still gives finitely many equilibria. -/
open Set
noncomputable section
namespace Chambers.SecPair.Up
open Chambers.Affine Wheel
variable {f : Coeff} {s t y z w : ℝ}
def pin (z y : ℝ) : Plane := (z*y,y)

theorem scale_gap (f : Coeff) (s t c : ℝ) (p : Plane) :
    gap f s t (c • p)=c^2*gap f s t p := by simp [gap,base,power,tangent];ring

theorem pin_eq {p : Plane} (hp : p.2≠0) : p=pin (p.1/p.2) p.2 :=
  Prod.ext (div_mul_cancel₀ _ hp).symm rfl

theorem pin_scale (z y : ℝ) : pin z y=y • (z,1) := by simp [pin,mul_comm]

theorem wedge_pair {p a b : Plane} (hp : 0<wedge p a)
    (h₁ : wedge p b=0) (h₂ : wedge a b=0) : b=0 := by
  apply Prod.ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;> apply mul_left_cancel₀ hp.ne' <;> unfold wedge at *
  · linear_combination a.1*h₁-p.1*h₂
  linear_combination a.2*h₁-p.2*h₂

namespace Root
variable (h : Root f)
include h

theorem expansion (s t z y w : ℝ) :
    hom (moved f s t) (pin z y) w=(w*y) • act (jac (moved f s t) 0) (z,1)+y^2 • hom (moved f s t) (z,1) 0 := by
  ext <;> simp [pin,hom,moved,act,jac,h.origin.1,h.origin.2] <;> ring

theorem off (hy : y≠0) :
    hom (moved f s t) (pin z y) w=0 ↔ w*Up.power f (z,1)+y*ang f (z,1)=0 ∧ gap f s t (z,1)=0 := by
  let p : Plane := (z,1)
  let a := act (jac (moved f s t) 0) p
  let b := hom (moved f s t) (pin z y) w
  have hp : wedge p a=Up.power f p := initial_eq ..
  have hh₁ : wedge p b=y*(w*Up.power f p+y*ang f p) := by
    have he : wedge p (hom (moved f s t) p 0)=ang f p := ang_eq ..
    unfold b
    rw [h.expansion,←hp,←he]
    simp [wedge,p,a];ring
  have hh₂ : wedge a b=y^2*gap f s t (z,1) := by
    have he : wedge a (hom (moved f s t) p 0)=gap f s t (z,1) := by simpa only [one_mul] using h.radial s t (z,1)
    unfold b
    rw [h.expansion,←he]
    simp [wedge,p,a];ring
  constructor
  · intro hb
    change b=0 at hb
    rw [hb] at hh₁ hh₂
    simp only [wedge,Prod.fst_zero,Prod.snd_zero,mul_zero,sub_self] at hh₁ hh₂
    exact ⟨(mul_eq_zero.mp hh₁.symm).resolve_left hy,(mul_eq_zero.mp hh₂.symm).resolve_left (pow_ne_zero _ hy)⟩
  rintro ⟨h₁,h₂⟩
  apply wedge_pair (p:=p) (a:=a) (by rw [hp];exact h.power (by simp [p]))
  · change wedge p b=0;rw [hh₁,show w*Up.power f p+y*ang f p=0 from h₁,mul_zero]
  change wedge a b=0;rw [hh₂,h₂,mul_zero]

theorem horizontal {p : Plane} (hp : p.2=0) (hv : hom (moved f s t) p w=0) : p=0 ∨ p=peg w := by
  have hh := congrArg Prod.snd hv
  simp [hom,moved,hp,h.origin.2,h.relations.2.1] at hh
  have he : f 7*(p.1*(p.1-w))=0 := by linarith only [hh]
  rcases mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left h.up.ne') with he|he
  · exact .inl (Prod.ext he hp)
  exact .inr (Prod.ext (sub_eq_zero.mp he) hp)

theorem side (hs : axis f*t≤s) (ht : 0≤t) : 0<amp f+s*f 7-t*f 1 := by
  linarith only [h.amp_pos,mul_le_mul_of_nonneg_right hs h.up.le,
    congrArg (t*·) h.amp_eq,mul_nonneg ht (Real.sqrt_nonneg (amp f))]

theorem simple_gap (hs : axis f*t≤s) (ht : 0≤t)
    (hg : ∀ z : ℝ, 0<gap f s t (z,1)) :
    LeadingRegular (moved f s t) ∧ Node.Elliptic.Sole (moved f s t) := by
  have hm (p : Plane) (w) (he : hom (moved f s t) p w=0) : p=0 ∨ p=peg w := by
    apply h.horizontal _ he
    by_contra hn
    rw [pin_eq hn] at he
    exact (hg _).ne' ((h.off hn).mp he).2
  refine ⟨fun _ hn he => hn ((hm _ _ he).elim id id),(h.knots _ _).1,?_,?_⟩
  · have he := still f s t
    have hh := h.sharp
    unfold Resonant.clear at he hh
    linarith only [he,hh,sq_nonneg (tr (moved f s t) 0)]
  intro p hp hn
  rw [(hm p 1 hp).resolve_left hn]
  have he := h.side hs ht
  unfold amp at he
  simp [det,moved,peg,h.relations.1,h.relations.2.1,h.relations.2.2]
  linarith only [he]

theorem finite_gap (hs : axis f*t≤s) (ht : 0≤t) (hg : ∀ z : ℝ, 0≤gap f s t (z,1)) :
    (zeros (moved f s t)).Finite := by
  let S := {p | vel (moved f s t) p=0 ∧ p.2≠0}
  have hS : S.Subsingleton := by
    rintro p ⟨hp,hp'⟩ q ⟨hq,hq'⟩
    let x:=p.1/p.2
    let y:=q.1/q.2
    have h₁ : p=pin x p.2 := pin_eq hp'
    have h₂ : q=pin y q.2 := pin_eq hq'
    rw [h₁,vel,h.off hp',one_mul] at hp
    rw [h₂,vel,h.off hq',one_mul] at hq
    have hh : x=y := by
      by_contra hn
      have hm := hg ((x+y)/2)
      have hb := mul_pos (h.side hs ht) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
      have he := hp.2
      have hf := hq.2
      unfold gap base Up.power Up.tangent at he hf hm
      linarith only [he,hf,hm,hb]
    rw [hh] at h₁ hp
    have hn : ang f (y,1)≠0 := by
      intro he;rw [he,mul_zero,add_zero] at hp
      exact (h.power (p:=(y,1)) (by simp)).ne' hp.1
    have he : p.2=q.2 := mul_right_cancel₀ hn (by linarith only [hp.1,hq.1])
    exact h₁.trans ((congrArg (pin y) he).trans h₂.symm)
  apply ((hS.finite.insert (peg 1)).insert 0).subset
  intro p hp
  by_cases hn : p.2=0
  · rcases h.horizontal hn hp with h|h
    · exact .inl h
    exact .inr (.inl h)
  exact .inr (.inr ⟨hp,hn⟩)

end Root
end Chambers.SecPair.Up
