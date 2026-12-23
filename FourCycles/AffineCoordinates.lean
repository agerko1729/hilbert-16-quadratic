module

public import FourCycles.AffineFamily

@[expose] public section

/-!
# Which fields are reached by the affine perturbation?

For nonconstant divergence the three parameters are unique. They
describe exactly the fields with the same quadratic part, divergence,
and normal component along the zero-divergence line. In particular
the parameters can be recovered using field operations alone.
-/

namespace FourCycles.AffineFamily
open Retention
noncomputable section

def Nonconstant (F : Field) : Prop :=
  (divergence F).x ≠ 0 ∨ (divergence F).y ≠ 0

def SameData (F G : Field) : Prop :=
  G.quad = F.quad ∧ divergence G = divergence F ∧
    ∀ z, F.trace z = 0 → normal G z = normal F z

theorem same (F : Field) (p : Parameter) : SameData F (family F p) :=
  ⟨quad F p,div F p,fun _ hz => normal_fixed hz p⟩

/-- Invert the three free affine coefficients in one component.
Use the other component if the first denominator vanishes. -/
def coordinates (F G : Field) : Parameter :=
  let d := divergence F
  if d.x ≠ 0 then
    let a := (G.Y.x - F.Y.x) / (2*d.x)
    ![a,(G.Y.y - F.Y.y - d.y*a) / d.x,(G.Y.c - F.Y.c - d.c*a) / d.x]
  else
    let b := (F.X.y - G.X.y) / (2*d.y)
    ![(F.X.x - G.X.x - d.x*b) / d.y,b,(F.X.c - G.X.c - d.c*b) / d.y]

variable {F G : Field}

theorem coordinates_family (h : Nonconstant F) (p : Parameter) :
    coordinates F (family F p) = p := by
  funext i
  by_cases hx : (divergence F).x ≠ 0
  · fin_cases i <;>
      simp [coordinates,hx,family,perturb,Affine.perturb,affine,vy,Affine.add,Affine.scale] <;>
      field_simp <;> ring
  · have hy := h.resolve_left hx
    fin_cases i <;>
      simp [coordinates,hx,family,perturb,Affine.perturb,affine,vx,Affine.add,Affine.scale] <;>
      field_simp <;> ring

theorem injective (h : Nonconstant F) : Function.Injective (family F) :=
  Function.LeftInverse.injective (coordinates_family h)

private theorem poly_eq {P Q : Poly} (hq : P.quad = Q.quad)
    (hx : P.x = Q.x) (hy : P.y = Q.y) (hc : P.c = Q.c) : P = Q := by
  cases P
  cases Q
  simp [Poly.quad] at hq
  simp_all

private theorem on_line (h : SameData F G) {p : Parameter} {z : Plane} (hz : F.trace z = 0) :
    (divergence F).x * ((family F p).X.eval z - G.X.eval z) +
      (divergence F).y * ((family F p).Y.eval z - G.Y.eval z) = 0 := by
  have he := (normal_fixed hz p).trans (h.2.2 z hz).symm
  unfold normal at he
  rw [div,h.2.1] at he
  dsimp only [Field.eval] at he
  linear_combination he

private theorem affine_diff {P Q : Poly} (h : P.quad = Q.quad) (z : Plane) :
    P.eval z - Q.eval z = (P.x-Q.x)*z.1 + (P.y-Q.y)*z.2 + (P.c-Q.c) := by
  have he := congrArg (fun f => f.eval z) h
  dsimp [Poly.quad,Poly.eval] at he
  unfold Poly.eval
  linear_combination he

/-- The full divergence determines one diagonal entry from the other.
The normal component then determines the two remaining coefficients. -/
theorem family_coordinates (hn : Nonconstant F) (h : SameData F G) :
    family F (coordinates F G) = G := by
  let p := coordinates F G
  let H := family F p
  have he : H.quad = G.quad := (quad F p).trans h.1.symm
  have hX : H.X.quad = G.X.quad := congrArg Field.X he
  have hY : H.Y.quad = G.Y.quad := congrArg Field.Y he
  have ht : H.X.x + H.Y.y = G.X.x + G.Y.y :=
    congrArg Affine.c ((div F p).trans h.2.1.symm)
  suffices H.X = G.X ∧ H.Y = G.Y by
    exact congr (congrArg Field.mk this.1) this.2
  by_cases hx : (divergence F).x ≠ 0
  · have ey : H.Y = G.Y := by
      apply poly_eq hY <;>
        simp [H,p,coordinates,hx,family,perturb,Affine.perturb,affine,vy,Affine.add,Affine.scale] <;>
        field_simp <;> ring
    rw [ey] at ht
    have ex := add_right_cancel ht
    have hl (y : ℝ) : (H.X.y - G.X.y)*y + (H.X.c - G.X.c) = 0 := by
      let d := divergence F
      let z : Plane := (-(d.y*y + d.c)/d.x,y)
      have hz : F.trace z = 0 := by
        rw [← divergence_eval]
        dsimp [Affine.eval,z,d]
        field_simp
        ring
      have hh := on_line (p := p) h hz
      change _ * (H.X.eval z - G.X.eval z) + _ * (H.Y.eval z - G.Y.eval z) = 0 at hh
      rw [ey,sub_self,mul_zero,add_zero,affine_diff hX,ex,sub_self,zero_mul,zero_add] at hh
      exact (mul_eq_zero.mp hh).resolve_left hx
    exact ⟨poly_eq hX ex (by linarith [hl 0,hl 1]) (by linarith [hl 0]),ey⟩
  · have hy := hn.resolve_left hx
    have ex : H.X = G.X := by
      apply poly_eq hX <;>
        simp [H,p,coordinates,hx,family,perturb,Affine.perturb,affine,vx,Affine.add,Affine.scale] <;>
        field_simp <;> ring
    rw [ex] at ht
    have ey := add_left_cancel ht
    have hl (x : ℝ) : (H.Y.x - G.Y.x)*x + (H.Y.c - G.Y.c) = 0 := by
      let d := divergence F
      let z : Plane := (x,-(d.x*x + d.c)/d.y)
      have hz : F.trace z = 0 := by
        rw [← divergence_eval]
        dsimp [Affine.eval,z,d]
        field_simp
        ring
      have hh := on_line (p := p) h hz
      change _ * (H.X.eval z - G.X.eval z) + _ * (H.Y.eval z - G.Y.eval z) = 0 at hh
      rw [ex,sub_self,mul_zero,zero_add,affine_diff hY,ey,sub_self,zero_mul,add_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_left hy
    exact ⟨ex,poly_eq hY (by linarith [hl 0,hl 1]) ey (by linarith [hl 0])⟩

theorem classification (hn : Nonconstant F) :
    SameData F G ↔ ∃! p, family F p = G := by
  refine ⟨fun h => ⟨_,family_coordinates hn h,fun p hp => injective hn
    (hp.trans (family_coordinates hn h).symm)⟩,?_⟩
  rintro ⟨p,rfl,_⟩
  exact same F p

end
end FourCycles.AffineFamily
