import LineNormal261

/-! The invariant-line theorem needed for separation of
multi-orbit chambers. The bound is stated on the full
complement of the cycle discriminant. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Line
open Chambers.Affine
variable {f : Coeff} {a v : Plane}

def invariant (f : Coeff) (a v : Plane) :=
  v ≠ 0 ∧ ∀ t : ℝ, wedge v (vel f (a + t • v)) = 0

def flat (f : Coeff) := f 6=0 ∧ f 7=0 ∧ f 9=0

theorem xy_of (h : ∀ x y : ℝ, (vel f (x,y)).2 = x*y) : xy f := by
  have h₀ := h 0 0
  have h₁ := h 0 1
  have h₂ := h 0 (-1)
  have h₃ := h 1 0
  have h₄ := h (-1) 0
  have h₅ := h 1 1
  simp [vel,hom] at h₀ h₁ h₂ h₃ h₄ h₅
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem flat.shear (h : flat f) (hf : f ∈ Chambers.U) (hb : f 10 ≠ 0) : (field f).cycles.encard ≤ 1 := by
  let M : Matrix2 := ((f 10,0),(f 11,1))
  let u : Plane := (f 8,0)
  have hn : determinant M ≠ 0 := by simpa [M,determinant,wedge] using hb
  let g := change M u f
  have he : Pushes M u f g := change_spec M u f hn
  have hg : xy g := by
    apply xy_of
    intro x y
    let r := (x-f 11*y-f 8)/f 10
    have hh : r*f 10 = x-f 11*y-f 8 := div_mul_cancel₀ _ hb
    have ht : act M (r,y)+u = (x,y) := by ext <;> simp [M,u,act]; linarith
    rw [←ht,he.forward]
    simp [act,M,vel,hom,h.1,h.2.1,h.2.2]
    linear_combination y*hh
  rw [he.conjugacy.cycle_count]
  exact hg.unique (he.regular.mpr hf)

theorem flat.unique (h : flat f) (hf : f ∈ Chambers.U) : (field f).cycles.encard ≤ 1 := by
  let z : Coeff := ![0,0,0,0,0,0,0,0,0,0,1,0]
  obtain ⟨t,⟨hg,he⟩,hh⟩ := ((perturb f z hf).and (generic (f 10))).exists
  have ht : flat (f+t • z) := by simpa [flat,z] using h
  rw [←he]
  exact ht.shear hg (by simpa [z] using hh)

def axis (v : Plane) : Matrix2 := ((v.1,-v.2),(v.2,v.1))
theorem invariant.bound (h : invariant f a v) (hf : f ∈ Chambers.U) :
    (field f).cycles.encard ≤ 1 := by
  let M := axis v
  let u := -act M a
  let g := change M u f
  have hm : determinant M = Affine.sq v := by simp [M,axis,Affine.sq,determinant,wedge]; ring
  have hn := (sq_pos h.1).ne'
  have he : Pushes M u f g := change_spec M u f (hm.trans_ne hn)
  have hh (t : ℝ) : (vel g (t,0)).2 = 0 := by
    have hv : act M v = (Affine.sq v,0) := by ext <;> simp [M,axis,act,Affine.sq] <;> ring
    have hu : act M (a+(t/Affine.sq v) • v) + u = (t,0) := by
      rw [act_add,act_scale,hv]
      have h' : ∀ b : Plane, act M a + b + u = b := by intro b; unfold u; abel
      rw [h']
      ext <;> simp [hn]
    rw [←hu,he.forward]
    have hw := h.2 (t/Affine.sq v)
    simp only [act,M,axis,wedge] at *
    linarith
  have hg : flat g := by
    have h₀ := hh 0
    have h₁ := hh 1
    have h₂ := hh (-1)
    simp [vel,hom] at h₀ h₁ h₂
    exact ⟨by linarith,by linarith,by linarith⟩
  rw [he.conjugacy.cycle_count]
  exact hg.unique (he.regular.mpr hf)

end Chambers.Line
