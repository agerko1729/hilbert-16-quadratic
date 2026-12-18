import BautinExchange261
import BautinWall261

/-! The larger horizontal direction and the angular gap used
on the two negative-T bands. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Bautin
open FourCycles (Params)
open Sky
variable {q c : ℝ}

def gap (q c : ℝ) := -(opposite q c).θ*(1-q)*(1+2*q)^2

structure Wide (q c : ℝ) : Prop extends Range q c where
  large : 1/3<q
  wing : c<0
  down : (opposite q c).θ<0

namespace Wide
variable (h : Wide q c)
include h

theorem positive : 0<q := by linarith [h.large]
theorem pos : 0<gap q c :=
  mul_pos (mul_pos (neg_pos.mpr h.down) (sub_pos.mpr h.upper)) (sq_pos_of_pos h.lower)

theorem relation : (1-q)*(1+2*q)^2*(opposite q c).C= -q*(1+q)-gap q c := by
  have hq := h.lower
  have hk := sub_pos.mpr h.upper
  unfold gap Params.θ Params.k
  change _ = -q*(1+q) - (-((opposite q c).C+q*(1+q)/((1-q)*(1+2*q)^2))*(1-q)*(1+2*q)^2)
  have := h.positive
  field_simp
  ring

theorem contrast : (1+2*q)^2*(1+4*(1-q)*(opposite q c).C)=1-4*gap q c := by
  linarith only [h.relation]

theorem endneg : (opposite q c).C<0 := by
  have hq := h.positive
  have hk := sub_pos.mpr h.upper
  have h₁ := h.pos
  apply neg_of_mul_neg_right _ (show 0≤(1-q)*(1+2*q)^2 by positivity)
  rw [h.relation];nlinarith only [h₁,hq,sq_nonneg q]

def profile : BautinMixed.Profile :=
  ⟨q,A q,A q,A q*BautinArc.scale q,h.positive,h.upper,h.hp.1,h.hp.1,
    mul_pos h.hp.1 (div_pos (by linarith [h.upper]) (by linarith [h.large]))⟩

theorem shape : BautinArc.Third h.profile := by
  have ha : A q=BautinArc.area q := by unfold A BautinArc.area;ring
  exact ⟨h.large,ha,rfl,congrArg (· * BautinArc.scale q) ha⟩

theorem j : (opposite q c).j=
    (1+q)*((1-A q)^2+A q/(1-q))/(1+2*q)^2-(opposite q c).θ*A q*h.profile.S := by
  have h₀ := sub_pos.mpr h.upper
  have h₁ := h.lower
  have h₂ : 0<4-2*q := by linarith [h.upper]
  have h₃ : 0<3*q-1 := by linarith [h.large]
  have hc := h.damping
  rw [h.toRange.theta]
  dsimp [opposite,profile,A,BautinArc.scale]
  generalize hA : 1+2*q=x at h₁ ⊢
  generalize hB : 4-2*q=y at h₂ ⊢
  generalize hC : 3*q-1=z at h₃ ⊢
  field_simp
  rw [←hA,←hB,←hC]
  ring

theorem e : (opposite q c).e=
    (1+q)*(1-2*q)*(1-A q)/((1-q)*(1+2*q)^2)-(opposite q c).θ*(A q-h.profile.S) := by
  have h₀ := sub_pos.mpr h.upper
  have h₁ := h.lower
  have h₂ : 0<4-2*q := by linarith [h.upper]
  have h₃ : 0<3*q-1 := by linarith [h.large]
  have hc := h.damping
  rw [h.toRange.theta]
  dsimp [opposite,profile,A,BautinArc.scale]
  generalize hA : 1+2*q=x at h₁ ⊢
  generalize hB : 4-2*q=y at h₂ ⊢
  generalize hC : 3*q-1=z at h₃ ⊢
  field_simp
  rw [←hA,←hB,←hC]
  ring

theorem mirror (hf : Pure (model (opposite q c))) (he : circuit (model (opposite q c))) :
    Nonempty (Flight (opposite q c).flipped) := by
  have hu : Upper (opposite q c) :=
    ⟨h.positive,h.upper,div_pos h.hp.1 h.lower,h.endneg,fun _ hh _ => hf.boundary hh⟩
  exact hu.opposite h.hp h.down.ne h.toRange.mismatch hf he

end Wide
end Chambers.Bautin
