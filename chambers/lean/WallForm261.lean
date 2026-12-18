import WallOrbit261

/-! When the image of a secant under the marked Jacobian
is angular, the transverse square vanishes in the secant
frame. No normalization of the determinant is needed. -/
open Set Function
noncomputable section
namespace Chambers.Wall
open Chambers.Affine
variable {f : Coeff} {v : Plane}

def frame (f : Coeff) (v : Plane) : Matrix2 := (v,-act (jac f 0) v)

theorem direct (hc : CW f 0) (hn : v ≠ 0) : 0 < determinant (frame f v) := by
  have he := hc v hn
  simp only [wedge,determinant,frame,Prod.fst_neg,Prod.snd_neg] at *
  linarith

theorem to_form {g : Coeff} (hz : vel g 0 = 0) (hv : vel g (1,0) = 0)
    (hy : act (jac g 0) (1,0) = (0,-1)) (ha : ang g (0,1) = 0) :
    g = form ⟨g 2,-g 4,g 8,g 10,g 11⟩ := by
  simp [vel,hom,act,jac,Prod.ext_iff,ang] at hz hv hy ha
  ext i; fin_cases i <;> simp [form] <;> linarith

theorem secant_form (hc : CW f 0) (hn : v ≠ 0) (hz : vel f 0 = 0) (hv : vel f v = 0)
    (ha : ang f (act (jac f 0) v) = 0) :
    ∃ M p, Pushes M 0 f (form p) ∧ act M v = (1,0) ∧
      act M (act (jac f 0) v) = (0,-1) := by
  let A := frame f v
  let M := inv A
  have hd : determinant A ≠ 0 := (direct hc hn).ne'
  have hx : act A (1,0) = v := by simp [A,frame,act]
  have ht : act A (0,-1) = act (jac f 0) v := by ext <;> simp [A,frame,act]
  have hx' : act M v = (1,0) := hx ▸ inv_act A (1,0) hd
  have hy' : act M (act (jac f 0) v) = (0,-1) := ht ▸ inv_act A (0,-1) hd
  let g := change M 0 f
  have h : Pushes M 0 f g := change_spec M 0 f (inv_nondegenerate A hd)
  have h₀ : vel g 0 = 0 := by simpa [act_zero,hz] using h.forward 0
  have h₁ : vel g (1,0) = 0 := by simpa [hx',hv,act_zero] using h.forward v
  have h₂ : act (jac g 0) (1,0) = (0,-1) := by
    have he := congrArg (fun B => act B v) (h.derivative 0)
    simpa only [act_zero,add_zero,act_comp,hx',hy'] using he
  have h₃ : ang g (0,1) = 0 := by
    have he := h.angular (act (jac f 0) v)
    rw [hy',ha,mul_zero] at he
    simpa [ang,hom] using he
  refine ⟨M,⟨g 2,-g 4,g 8,g 10,g 11⟩,?_,hx',hy'⟩
  rwa [←to_form h₀ h₁ h₂ h₃]

theorem occupied_push {M : Matrix2} {g : Coeff} (h : Pushes M 0 f g)
    (ho : occupied f 0) : occupied g 0 := by
  have he := h.sizes_eq 0
  rw [act_zero,add_zero] at he
  rw [occupied_iff,←he]
  exact occupied_iff.mp ho

theorem saddle_push {M : Matrix2} {g : Coeff} (h : Pushes M 0 f g)
    (hv : v ∈ Zeros.saddles f) : act M v ∈ Zeros.saddles g := by
  obtain ⟨hz,hd⟩ := hv
  have he := h.forward v
  have ht := (h.eigenvalues v).2
  change vel f v = 0 at hz
  rw [add_zero,hz,act_zero] at he
  rw [add_zero] at ht
  exact ⟨he,ht.trans_lt hd⟩

theorem source_push {M : Matrix2} {g : Coeff} (h : Pushes M 0 f g)
    (hv : v ∈ Zeros.sources f) : act M v ∈ Zeros.sources g := by
  obtain ⟨hz,hd,hr⟩ := hv
  have he := h.forward v
  have ht := (h.eigenvalues v)
  change vel f v = 0 at hz
  rw [add_zero,hz,act_zero] at he
  rw [add_zero] at ht
  exact ⟨he,ht.2.symm ▸ hd,ht.1.symm ▸ hr⟩

theorem inject {M : Matrix2} {g : Coeff} (h : Pushes M 0 f g) : Injective (act M) :=
  LeftInverse.injective (g:=act (inv M)) fun z => inv_act M z h.nonsingular

end Chambers.Wall
