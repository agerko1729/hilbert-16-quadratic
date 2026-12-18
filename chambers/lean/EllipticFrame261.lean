import EllipticNear261
import ChartRect261
import NodeRising261

/-! Polynomial conditions for the degree-zero return chart.
The chosen horizontal root and its perpendicular are used
without normalization so all denominators are cleared. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Node.Elliptic
open Chambers.Affine
variable {a b : ℝ} {f g : Coeff}

theorem same_lead (he : Unfold.same f g) :
    f 3=g 3 ∧ f 4=g 4 ∧ f 5=g 5 ∧ f 9=g 9 ∧ f 10=g 10 ∧ f 11=g 11 := by
  have h := he (1,0)
  have k := he (0,1)
  have l := he (1,1)
  simp [hom] at h k l
  exact ⟨h.1,by linarith only [h.1,k.1,l.1],k.1,h.2,by linarith only [h.2,k.2,l.2],k.2⟩

theorem direct_tags {A : Matrix2} {u : Plane} (hg : Pushes A u f g)
    (hh : ¬badInfinity f) (ha : 0 < determinant A) :
    leadingTag f=leadingTag g ∧ angularTag f=angularTag g := by
  have ht := infinity_tags (joined_infinity_change hh ha)
  have he : Unfold.same (change A 0 f) g := by
    intro v
    rw [←act_inv _ v ha.ne',(change_spec _ _ _ ha.ne').boundary,hg.boundary]
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := same_lead he
  simpa only [leadingTag,angularTag,h₁,h₂,h₃,h₄,h₅,h₆] using ht

theorem degree_zero (h : Chart.Rect f) (hi : ¬badInfinity f)
    (hl : leadingTag f=0) (ha : angularTag f=1) :
    (f 3<0 ∨ 1<f 3) ∧ (f 4)^2+4*(1-f 3)*f 5<0 := by
  obtain ⟨_,_,h₁,h₂,h₃⟩ := h
  obtain ⟨hh,hd⟩ := (infinity_regular_iff f).mp hi
  have hδ : delta f<0 := by
    rcases lt_or_gt_of_ne hd with h|h
    · exact h
    have he : angularTag f=3 := ite_eq_left h
    omega
  have hD : (f 4)^2+4*(1-f 3)*f 5<0 := by
    rw [show delta f=(1-f 3)^2*((f 4)^2+4*(1-f 3)*f 5) by simp [delta,Binary.delta,h₁,h₂,h₃];ring] at hδ
    exact neg_of_mul_neg_right hδ (sq_nonneg _)
  have hp : 0≤f 3*f 5 := by
    by_contra! hn
    simp only [leadingTag,Binary.leadingClass,h₁,h₂,h₃] at hl
    rw [show Binary.resultant (f 3) (f 4) (f 5) 0 1 0=f 3*f 5 by simp [Binary.resultant],ite_eq_left hn] at hl
    split_ifs at hl; omega
  have hn : f 3≠0 := by
    intro he
    exact hh (1,0) (by simp) (by simp [hom,he,h₁])
  refine ⟨?_,hD⟩
  rcases lt_or_gt_of_ne hn with h|h
  · exact .inl h
  right
  by_contra! he
  have ht := mul_nonneg (sub_nonneg.mpr he) (nonneg_of_mul_nonneg_right hp h)
  linarith only [hD,ht,sq_nonneg (f 4)]

def edge (a : ℝ) (f : Coeff) : Plane := (-f 5,-f 9/a)
def align (v : Plane) : Matrix2 := ((v.1,-v.2),(v.2,v.1))

theorem edge_root (h : Factored f a b) (hd : b^2<4*a) : ang f (edge a f)=0 := by
  obtain ⟨u,v,h⟩ := h
  have hu := h (1,0)
  have hv := h (0,1)
  simp [ang,Q,hom] at hu hv
  have ha : a≠0 := (show 0<a by linarith only [hd,sq_nonneg b]).ne'
  rw [h,show edge a f=(v,-u) by ext <;> simp [edge,hu,hv,neg_div,ha]]
  dsimp;ring

theorem align_det (v : Plane) : determinant (align v)=Affine.sq v := by unfold determinant align wedge Affine.sq;ring
theorem align_edge (v : Plane) : act (align v) v=(Affine.sq v,0) := by ext <;> simp [align,act,Affine.sq] <;> ring
theorem align_cross (v : Plane) : act (align v) (perp v)=(0,Affine.sq v) := by ext <;> simp [align,act,Affine.sq,perp] <;> ring

def rawV (a : ℝ) (f : Coeff) (v : Plane) := act (align (edge a f)) (hom f v 0)
def firstV (a : ℝ) (f : Coeff) := rawV a f (edge a f)
def lastV (a : ℝ) (f : Coeff) := rawV a f (perp (edge a f))
def midV (a : ℝ) (f : Coeff) := rawV a f (edge a f+perp (edge a f))-firstV a f-lastV a f
def code (a : ℝ) (f : Coeff) :=
  let x := (firstV a f).1
  let y := (lastV a f).2
  let r := midV a f
  r.2*(r.2+x)*(r.2+2*x)*(r.1*r.2+y*(r.2-2*x))

theorem code_same (he : Unfold.same f g) : code a f=code a g := by
  obtain ⟨_,_,hc,hd,_,_⟩ := same_lead he
  simp only [code,firstV,lastV,midV,rawV,edge,hc,hd,show ∀ p,hom f p 0=hom g p 0 from he]

end Chambers.Node.Elliptic
