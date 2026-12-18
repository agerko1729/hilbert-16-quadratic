import OvalZoom261
import SecRow261
open Set
noncomputable section
namespace Chambers.Fence
open Chambers.Affine
open Offset (Raw)
variable {f : Coeff} {p : Raw} {m n : Plane}

def unpack (f : Coeff) : Raw := ⟨f 3,f 4,f 5,f 1,f 2,f 0,f 6⟩
theorem unpack_spec (h : Chart.Rect f) : (unpack f).make=f := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  ext i;fin_cases i <;> simp [unpack,Raw.make,h₁,h₂,h₃,h₄,h₅]
theorem rectangular (p : Raw) : Chart.Rect p.make := by simp [Chart.Rect,Raw.make]

theorem align (hf : f∈U) (hl : leadingTag f=2) :
    ∃ (p : Raw) (A : Matrix2) (t : Plane), Pushes A t f p.make ∧ 0<determinant A := by
  obtain ⟨X,hX,hf',hj⟩ := Affine.normalize hf
  let g := change X 0 f
  have hh : g 9=0 := hf'.1
  have ht : leadingTag g=2 := (linear_regular_tag hf hX 0).2.symm.trans hl
  have hv : g 10≠0 := by
    have hh' := Binary.definite_iff.mp ht 1 0 (.inl one_ne_zero)
    intro hz;simp [Binary.halfJac,hh,hz] at hh'
  have hu := Chart.shear_direct hv
  have hb := (change_spec X 0 f hX.ne').comp
    (change_spec (Chart.shear g) (Chart.offset g) g hu.ne')
  refine ⟨unpack (Chart.process g),compose (Chart.shear g) X,act (Chart.shear g) 0+Chart.offset g,?_,?_⟩
  · rw [unpack_spec (Chart.processed hv hh)];exact hb
  rw [det_comp];exact mul_pos hu hX

theorem profile_oval (hf : p.make∈U) (hl : leadingTag p.make=2) (ha : angularTag p.make=1)
    (hg : 0<p.g) : Oval p := by
  obtain ⟨hq,hc,hd⟩ := Trio.normal (rectangular p) hf hl ha
  change 0<p.q at hq
  change p.C<0 at hc
  change p.B^2<4*(1-p.q)*(-p.C) at hd
  have hj := pos_of_mul_pos_left ((sq_nonneg p.B).trans_lt hd) (neg_pos.mpr hc).le
  exact ⟨hq,by linarith only [hj],by linarith only [hd],hg⟩

theorem carries_occ (hf : p.make∈U) (hz : vel p.make m=0) :
    Carries p m ↔ occupied p.make m := by
  rw [carries_iff]
  constructor
  · rintro ⟨G,hG,hs⟩
    exact ⟨G,Return.orbit_isolated (fun e => no_event hf (.inr (.inr (.inl e)))) hG,
      (by rw [field_eval];exact hz),hs⟩
  rintro ⟨G,hG,_,hs⟩
  exact ⟨G,hG.1,hs⟩
end Chambers.Fence
