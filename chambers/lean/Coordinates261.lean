import DiskZeros261
import Rates261

/-! At each hyperbolic zero a fixed linear projection intertwines the
ambient derivative on the tangent plane with a hyperbolic 2 by 2 matrix. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Local
open Lyap

structure Mat where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def Mat.eval (A : Mat) (x : Plane) : Plane :=
  (A.a*x.1+A.b*x.2, A.c*x.1+A.d*x.2)
def Mat.trace (A : Mat) := A.a+A.d
def Mat.det (A : Mat) := A.a*A.d-A.b*A.c

structure Coordinates (f : Coeff) (p : Space) where
  proj : Space → Plane
  mapD : ∀ {x : ℝ → Space} {v t}, HasDerivAt x v t → HasDerivAt (proj ∘ x) (proj v) t
  cont : Continuous proj
  scale : ∀ (r:ℝ) u, proj (r • u) = r • proj u
  inj : ∀ u, dot p u = 0 → proj u = 0 → u = 0
  A : Mat
  act : ∀ u, dot p u = 0 → proj (compactD f p u) = A.eval (proj u)
  hyp : A.det < 0 ∨ (0 < A.det ∧ A.trace ≠ 0)
  sign : A.det < 0 → saddle f p

def chart (p u : Space) : Plane :=
  (p.2*u.1.1 - p.1.1*u.2,p.2*u.1.2 - p.1.2*u.2)

def linear (f : Coeff) (p : Space) : Mat :=
  ⟨f 1*p.2 + 2*f 3*p.1.1 + f 4*p.1.2, f 2*p.2 + f 4*p.1.1 + 2*f 5*p.1.2,
   f 7*p.2 + 2*f 9*p.1.1 + f 10*p.1.2, f 8*p.2 + f 10*p.1.1 + 2*f 11*p.1.2⟩

theorem interior_of_hyp {f : Coeff} {p : Space} (hp : p ∈ Limit.fixed f)
    (he : det f (affine p) ≠ 0) (ht' : 0 < det f (affine p) → tr f (affine p) ≠ 0)
    (hw : 0 < p.2) : Nonempty (Coordinates f p) := by
  obtain ⟨hh,_⟩ := finite_zero hw.ne' hp.2
  have hr : radial f p = 0 := by simp [radial,hh]
  have hd : (linear f p).det = p.2^2 * det f (affine p) := by
    simp only [Mat.det,det,linear,affine]
    field_simp
  have ht : (linear f p).trace = p.2 * tr f (affine p) := by
    simp only [Mat.trace,tr,linear,affine]
    field_simp
  refine ⟨⟨chart p,?_,?_,?_,?_,linear f p,?_,?_,?_⟩⟩
  · intro x v t h
    exact (((Xrate h).const_mul _).sub ((Wrate h).const_mul _)).prodMk
      (((Yrate h).const_mul _).sub ((Wrate h).const_mul _))
  · unfold chart; fun_prop
  · intro r u; ext <;> simp [chart] <;> ring
  · intro u hu he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    change p.2*u.1.1 - p.1.1*u.2 = 0 at h₁
    change p.2*u.1.2 - p.1.2*u.2 = 0 at h₂
    unfold dot at hu
    have h₃ : u.2 = 0 := by
      linear_combination p.2 * hu - p.1.1 * h₁ - p.1.2 * h₂ - u.2 * hp.1.1
    simp [h₃, hw.ne'] at h₁ h₂
    exact Prod.ext (Prod.ext h₁ h₂) h₃
  · intro u _
    have h₁ := congrArg Prod.fst hh
    have h₂ := congrArg Prod.snd hh
    simp only [hom,Prod.fst_zero,Prod.snd_zero] at h₁ h₂
    apply Prod.ext <;> simp [chart,compactD,hr,Mat.eval,linear,homD]
    · linear_combination 2*u.2 * h₁
    · linear_combination 2*u.2 * h₂
  · rw [hd,ht]
    rcases lt_or_gt_of_ne he with h|h
    · exact .inl (mul_neg_of_pos_of_neg (sq_pos_of_pos hw) h)
    · exact .inr ⟨mul_pos (sq_pos_of_pos hw) h,mul_ne_zero hw.ne' (ht' h)⟩
  · rw [hd]
    intro h
    exact ⟨hp.1,hp.2,.inl ⟨hw,neg_of_mul_neg_right h (sq_nonneg _)⟩⟩

theorem interior {f : Coeff} {p : Space} (hf : ¬badFinite f) (hp : p ∈ Limit.fixed f)
    (hw : 0 < p.2) : Nonempty (Coordinates f p) := by
  have hv := (finite_zero hw.ne' hp.2).2
  exact interior_of_hyp hp (fun e => hf ⟨_,hv,.inl e⟩) (fun h e => hf ⟨_,hv,.inr ⟨h,e⟩⟩) hw

def polar (p : Plane) (u : Space) : Plane := (p.1*u.1.2-p.2*u.1.1,u.2)

def triangle (f : Coeff) (p : Plane) : Mat :=
  ⟨turn f p, p.1*(f 7*p.1+f 8*p.2)-p.2*(f 1*p.1+f 2*p.2), 0, -radial f (p,0)⟩

theorem equator {f : Coeff} {p : Plane} (hi : ¬badInfinity f) (hp : (p,0) ∈ Limit.fixed f) :
    Nonempty (Coordinates f (p,0)) := by
  have hd : p.1^2+p.2^2=1 := by simpa using hp.1.1
  obtain ⟨hv,ha⟩ := boundary_zero hd hp.2
  have ht : turn f p ≠ 0 := fun he => hi ⟨_,hv,ha,.inr he⟩
  have hr : radial f (p,0) ≠ 0 := by
    intro he
    have hc := congrArg Prod.fst hp.2
    simp only [compact,he,zero_mul,sub_zero,Prod.fst_zero,Prod.mk.eta] at hc
    exact hi ⟨_,hv,ha,.inl hc⟩
  have rebuild (u : Space) (hu : dot (p,0) u = 0) :
      u.1.1 = -p.2*(polar p u).1 ∧ u.1.2 = p.1*(polar p u).1 := by
    simp only [dot,zero_mul,add_zero] at hu
    constructor <;> simp only [polar]
    · linear_combination p.1*hu-u.1.1*hd
    · linear_combination p.2*hu-u.1.2*hd
  refine ⟨⟨polar p,?_,?_,?_,?_,triangle f p,?_,?_,?_⟩⟩
  · intro x v t h
    exact (((Yrate h).const_mul _).sub ((Xrate h).const_mul _)).prodMk (Wrate h)
  · unfold polar; fun_prop
  · intro r u; ext <;> simp [polar]; ring
  · intro u hu he
    obtain ⟨h₁,h₂⟩ := rebuild u hu
    rw [he] at h₁ h₂
    exact Prod.ext (Prod.ext (by simpa using h₁) (by simpa using h₂)) (congrArg (fun v : Plane => v.2) he)
  · intro u hu
    obtain ⟨h₁,h₂⟩ := rebuild u hu
    let k := (polar p u).1
    change u.1.1 = -p.2*k at h₁
    change u.1.2 = p.1*k at h₂
    have hr' : polar p (compactD f (p,0) u) =
        (p.1*(homD f (p,0) u).2 - p.2*(homD f (p,0) u).1 - radial f (p,0)*k,
         -radial f (p,0)*u.2) := by
      ext <;> simp [polar,compactD,k]; ring
    rw [hr']
    change _ = (turn f p*k + _*u.2, 0*k + -radial f (p,0)*u.2)
    apply Prod.ext
    · simp only [triangle,homD,h₁,h₂,turn,radial,hom]
      ring
    · ring
  · simp only [Mat.det,Mat.trace,triangle,mul_zero,sub_zero]
    rcases lt_or_gt_of_ne (mul_ne_zero ht (neg_ne_zero.mpr hr)) with h|h
    · exact .inl h
    · refine .inr ⟨h,fun he => ?_⟩
      rw [show radial f (p,0) = turn f p by linarith,mul_neg] at h
      exact h.not_ge (neg_nonpos.mpr (mul_self_nonneg _))
  · simp only [Mat.det,triangle,mul_zero,sub_zero,mul_neg,neg_neg_iff_pos]
    exact fun h => ⟨hp.1,hp.2,.inr ⟨rfl,h⟩⟩

theorem coordinates {f : Coeff} {p : Space} (hf : ¬badFinite f) (hi : ¬badInfinity f)
    (hp : p ∈ Limit.fixed f) : Nonempty (Coordinates f p) := by
  rcases hp.1.2.eq_or_lt with he|hw
  · have h : p = (p.1,0) := Prod.ext rfl he.symm
    rw [h] at hp ⊢
    exact equator hi hp
  · exact interior hf hp hw

end Chambers.Local
