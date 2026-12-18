import AscendConcave261
import BautinExchange261

/-! In a pure chart with just one direction at infinity, a chain
would require a nonhorizontal terminal saddle. -/
open Set
noncomputable section
namespace Chambers.Ascend
open FourCycles (Params)
open Bautin (model)
open Bautin.Sky
variable {p : Params} {m : Plane}

@[simp] theorem model_field (p : Params) : field (model p)=p.field := rfl
theorem evalu (p : Params) (m : Plane) : p.field.eval m=vel (model p) m := field_eval (model p) m
theorem trace (p : Params) (m : Plane) : p.field.trace m=tr (model p) m := field_trace (model p) m
theorem determinant (p : Params) (m : Plane) : p.field.det m=det (model p) m := field_det (model p) m

namespace OneSide
variable (h : OneSide p)
include h

theorem flip : OneSide p.flipped := ⟨one_div_pos.mpr h.pos,h.left,h.right,h.contrast⟩
theorem down : p.C<0 := by simpa using h.base_neg 0
theorem g_pos : 0<g p := div_pos h.pos (by linarith only [h.left])
theorem horizontal (he : ang (model p) m=0) : m.2=0 := by
  obtain ⟨x,y⟩ := m
  change y=0
  by_contra hy
  have hr : p.k*x^2-x*y=p.C*y^2 := by
    apply mul_left_cancel₀ hy
    simp [ang,hom,model] at he
    unfold Params.k
    linarith only [he]
  have hu := h.base_neg (x/y)
  have hh : p.C+x/y-p.k*(x/y)^2=0 := by field_simp;linarith only [hr]
  linarith only [hh,hu]

theorem infinity : ¬badInfinity (model p) := by
  rintro ⟨⟨x,y⟩,hv,he,hyp⟩
  have hy : y=0 := h.horizontal he
  subst y
  have hx : x≠0 := fun hh => hv (by simp [hh])
  have hq := h.left.ne'
  rcases hyp with hh|hh
  · simpa [hom,model,hx,hq] using congrArg Prod.fst hh
  have hr : turn (model p) (x,0)=p.k*x^3 := by simp [turn,model,Params.k];ring
  exact mul_ne_zero (sub_pos.mpr h.right).ne' (pow_ne_zero _ hx) (hr.symm.trans hh)

theorem upper (hf : Pure (model p)) : Upper p :=
  ⟨h.left,h.right,h.g_pos,h.down,fun _ hv _ => hf.boundary hv⟩

theorem no_west {N : Network (model p)} (hu : Upper p) : west∉N.knots := by
  intro ha
  obtain ⟨v,_,hv,_⟩ := hu.connect ha
  obtain ⟨_,he,_⟩ := hv.shape (sub_pos.mpr h.right) h.down
  linarith only [he,h.base_neg (Bautin.Sky.slope v)]

theorem no_chain (hf : Pure (model p)) : ¬circuit (model p) := by
  intro he
  obtain ⟨N⟩ := network_of_circuit he
  obtain ⟨v,hv⟩ := N.inhabit
  have he := hf.boundary (N.isSaddle hv)
  have hu := h.upper hf
  obtain ⟨M,hM⟩ := mirrored h.hp hv he
  have hm := hu.mirror h.hp hf
  rcases lt_trichotomy v.1.2 0 with hh|hh|hh
  · exact h.flip.no_west hm (hm.west_of_north hM ⟨by simp [he],neg_pos.mpr hh,M.isSaddle hM⟩)
  · rcases yaxis v (N.isSaddle hv).1 he hh with rfl|rfl
    · exact h.no_west hu hv
    apply h.flip.no_west (N:=M) hm
    simpa [east,west] using hM
  exact h.no_west hu (hu.west_of_north hv ⟨he,hh,N.isSaddle hv⟩)

end OneSide
end Chambers.Ascend
