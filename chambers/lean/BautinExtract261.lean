import BautinOuter261
import BautinWide261

/-! The negative-T chart can be drawn with a single horizontal
axis and two scalar parameters. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin
open Chambers.Affine
variable {q c r s u : ℝ}

def energy (q c : ℝ) := (1-q)*(1+2*q)^2-5*c^2*(q+3)

theorem wide_iff : Wide q c ↔ 1/3<q ∧ q<1 ∧ c<0 ∧ 0<energy q c := by
  have aux (h : Range q c) (hh : 1/3<q) : (opposite q c).θ<0 ↔ 0<energy q c := by
    have hv := h.lower
    have hu : 0<4-2*q := by linarith [h.upper]
    have hk := sub_pos.mpr h.upper
    have he := h.damping
    have hp : 0<5*c^2*(4-2*q)^2*(1-q)*(1+2*q)^2 := by positivity
    have ha : 1-3*q<0 := by linarith
    rw [h.theta,div_lt_iff₀ hp,zero_mul]
    constructor
    · intro h;exact ((mul_neg_iff.mp h).resolve_left fun h => ha.not_gt h.1).2
    exact mul_neg_of_neg_of_pos ha
  constructor
  · intro h;exact ⟨h.large,h.upper,h.wing,(aux h.toRange h.large).mp h.down⟩
  rintro ⟨hh,ht,hc,he⟩
  have h : Range q c := ⟨ht,by linarith,by linarith,by linarith,hc.ne,he.ne'⟩
  exact ⟨h,hh,hc,(aux h hh).mpr he⟩

def rad (q c : ℝ) := (1+2*q)/(-5*c)
def span (q c : ℝ) := -c/(1-q)
def ind (q : ℝ) := q/(1-q)
def pick (q c : ℝ) := basisPoint (rad q c) (span q c) (ind q)

theorem Wide.outer (h : Wide q c) : Outer (rad q c) (span q c) (ind q) := by
  have he := (wide_iff.mp h).2.2.2
  have hk := sub_pos.mpr h.upper
  have hc := neg_pos.mpr h.wing
  have hh := h.damping
  have hv : 0< -5*c := by linarith
  refine ⟨div_pos h.lower hv,div_pos hc hk,(lt_div_iff₀ hk).mpr (by linarith [h.large]),?_,?_⟩
  · unfold rad span ind
    field_simp;ring
  have hd : (5*(rad q c)^2-(3+4*ind q))*(5*c^2*(1-q))=energy q c := by
    unfold rad ind energy
    field_simp;ring
  apply sub_pos.mp
  exact pos_of_mul_pos_left (hd.symm ▸ he) (by positivity)

theorem Outer.wide (h : Outer r s u) : Wide (u/(1+u)) (-s/(1+u)) := by
  have hu : 0<1+u := by linarith [h.big]
  have hh := h.spos
  have hv : 0<(1+3*u)^2-5*s^2*(3+4*u) := by
    rw [h.norm]
    linarith only [mul_lt_mul_of_pos_right h.gap (sq_pos_of_pos hh)]
  apply wide_iff.mpr
  refine ⟨(lt_div_iff₀ hu).mpr (by linarith [h.big]),(div_lt_one hu).mpr (by linarith),
    div_neg_of_neg_of_pos (neg_neg_of_pos hh) hu,?_⟩
  have hd : energy (u/(1+u)) (-s/(1+u))* (1+u)^3 = (1+3*u)^2-5*s^2*(3+4*u) := by
    unfold energy;field_simp;ring
  exact pos_of_mul_pos_left (hd.symm ▸ hv) (by positivity)

theorem Outer.recover (h : Outer r s u) :
    pick (u/(1+u)) (-s/(1+u))=basisPoint r s u := by
  have hu : 0<1+u := by linarith [h.big]
  have hh := h.spos
  have ht : 1-u/(1+u)=1/(1+u) := by field_simp;ring
  have h₁ : rad (u/(1+u)) (-s/(1+u))=r := by
    unfold rad;field_simp;linarith only [h.norm]
  have h₂ : span (u/(1+u)) (-s/(1+u))=s := by
    unfold span;rw [ht];field_simp
  have h₃ : ind (u/(1+u))=u := by
    unfold ind;rw [ht];field_simp
  rw [pick,h₁,h₂,h₃]

theorem Wide.horizontal_push (h : Wide q c) :
    Pushes (matrix (rad q c) (span q c)) 0 (horizontal (q/(1-q)) (c/(1-q))) (F (pick q c)) := by
  have he : -span q c=c/(1-q) := by unfold span;ring
  rw [←he];exact h.outer.push

theorem Wide.pure (h : Wide q c) : Sky.Pure (model (opposite q c)) := by
  have hf := Sky.pure_canonical h.outer.components.2.2
  exact Sky.Pure.pull h.toRange.push.inverse ((Sky.Pure.pull h.horizontal_push hf).scale h.nz)

theorem extract {a : Plane} (hb : a.2<0) (ht : BautinBands.T a.1 a.2<0) :
    ∃ q c, Wide q c ∧ pick q c=a := by
  obtain ⟨r,s,u,h,e⟩ := outer_point hb ht
  exact ⟨_,_,h.wide,h.recover.trans e⟩
end Chambers.Bautin
