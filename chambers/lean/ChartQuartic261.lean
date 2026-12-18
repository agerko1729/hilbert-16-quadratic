import ChartDouble261
import ChartTriple261
import EmptySingle261
import NodalRegular261

/-! The equation for finite equilibria in rectangular coordinates.
The derivative of the quartic at a root gives its scaled determinant. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Chart
open Chambers.Affine
variable {f : Coeff} {x : ℝ} {p : Plane}

def rect (j d e k b c a : ℝ) : Coeff := ![j,d,e,k,b,c,a,0,0,0,1,0]
def quartic (f : Coeff) (x : ℝ) := f 3*x^4+f 1*x^3+(f 0-f 4*f 6)*x^2-f 2*f 6*x+f 5*(f 6)^2
def derivQ (f : Coeff) (x : ℝ) := 4*f 3*x^3+3*f 1*x^2+2*(f 0-f 4*f 6)*x-f 2*f 6
def pt (a x : ℝ) : Plane := (x,-a/x)

theorem Rect.point (h : Rect f) (hp : p ∈ zeros f) (ha : f 6 ≠ 0) :
    p.1 ≠ 0 ∧ p = pt (f 6) p.1 := by
  have hv := h.xy hp
  have hx := left_ne_zero_of_mul (hv.trans_ne (neg_ne_zero.mpr ha))
  refine ⟨hx,Prod.ext rfl ((eq_div_iff hx).mpr ?_)⟩
  rw [mul_comm,hv]

theorem Rect.root (h : Rect f) (hx : x ≠ 0) :
    pt (f 6) x ∈ zeros f ↔ quartic f x = 0 := by
  let p := pt (f 6) x
  have he : x^2*(vel f p).1 = quartic f x := by
    simp [vel,hom,p,pt,quartic]; field_simp; ring
  have ht : (vel f p).2 = 0 := by rw [h.transverse]; simp only [p,pt]; field_simp; ring
  change vel f p = 0 ↔ _
  rw [←he,mul_eq_zero]
  simp [hx,Prod.ext_iff,ht]

theorem Rect.determinant (h : Rect f) (hx : x ≠ 0) (hh : quartic f x = 0) :
    x*det f (pt (f 6) x) = derivQ f x := by
  have he : x*(x*det f (pt (f 6) x)-derivQ f x) = -2*quartic f x := by
    obtain ⟨h1,h2,h3,h4,h5⟩ := h
    simp [det,pt,derivQ,quartic,h1,h2,h3,h4,h5]
    field_simp; ring
  rw [hh,mul_zero] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hx)

theorem Rect.four (h : Rect f) {a k u v w z : ℝ} (ha : f 6 = a) (hn : a ≠ 0) (hk : k ≠ 0)
    (he : ∀ x, quartic f x = k*(x-u)*(x-v)*(x-w)*(x-z)) (hp : vel f p = 0) :
    p = pt a u ∨ p = pt a v ∨ p = pt a w ∨ p = pt a z := by
  obtain ⟨hx,hh⟩ := h.point hp (ha.trans_ne hn)
  have hq := (h.root hx).mp (show pt (f 6) p.1 ∈ zeros f by rw [←hh]; exact hp)
  rw [he] at hq
  simp only [mul_eq_zero,sub_eq_zero,hk,false_or] at hq
  rw [ha] at hh
  rcases hq with ((h|h)|h)|h <;> rw [h] at hh <;> tauto

theorem nonfocal_empty (hn : Nonfocal f) (hs : SimpleZeros f) (hi : ¬badInfinity f) :
    f ∈ emptySubset :=
  (noOrbit_iff_empty (hn.regular hi hs)).mp (hn.near hi hs).self_of_nhds.2.2.1

def ink (f : Coeff) := color Mixed mixed f + color Double double f + color Triple triple f

theorem ink_eq {a b : ↥U} (he : ConnectedComponents.mk a = ConnectedComponents.mk b) :
    ink a = ink b := by
  unfold ink; rw [mixed_label.same he,double_label.same he,triple_label.same he]

theorem ink_default (hm : ¬Mixed (profile f)) (hd : ¬Double (profile f)) (ht : ¬Triple (profile f)) :
    ink f = 0 := by simp [ink,color,hm,hd,ht]

open Classical in
theorem ink_read (hf : f ∈ U) (h : Form f) :
    ink f = (if Mixed (profile f) then mixed f else 0) +
      (if Double (profile f) then double f else 0) +
      (if Triple (profile f) then triple f else 0) := by
  have hc (P : Profile → Prop) (q : Coeff → ℕ) (hq : Label P q) :
      color P q f = if P (profile f) then q f else 0 := by
    by_cases ht : P (profile f)
    · rw [ite_eq_left ht]; exact hq.read hf ht h
    simp [color,ht]
  unfold ink
  rw [hc _ _ mixed_label,hc _ _ double_label,hc _ _ triple_label]

def Realized (w : Profile) (i : ℕ) := ∃ f ∈ emptySubset, profile f = w ∧ ink f = i

end Chambers.Chart
