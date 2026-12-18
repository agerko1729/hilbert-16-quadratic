import AscendSeptic261
import BautinEight261
import Occupied261

/-! Reflect the one-direction model into the source chamber with
clockwise principal rotation. All focal quantities are unchanged. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles (Params)
open Bautin (model)
open Chambers.Affine
open FourCycles.Focus.General (R K mode)
variable (f : Coeff) (m : Plane)

theorem mirror_mode : mode (field (reflect f)) (flipY m)=mode (field f) m := by
  have hy : (field (reflect f)).Y.dx (flipY m)= -(field f).Y.dx m := by
    simp [flipY,FourCycles.Poly.dx,field,reflect]
    ring
  have hx : (field (reflect f)).X.dx (flipY m)= (field f).X.dx m := by
    simp [flipY,FourCycles.Poly.dx,field,reflect]
  have hR : R (field (reflect f)) (flipY m)= -R (field f) m := by
    simp [R,hx,hy,div_neg]
  have hK : K (field (reflect f)) (flipY m)= -K (field f) m := by
    simp only [K,FourCycles.Confinement.freq,field_det,reflect_det,hy,div_neg]
  unfold mode
  simp only [FourCycles.Focus.General.poly,FourCycles.Focus.General.wave,FourCycles.Focus.General.back,
    FourCycles.Focus.General.frame,hR,hK]
  simp [FourCycles.Focus.General.original,field,reflect,div_neg]
  repeat' constructor
  all_goals ring

theorem mirror_jac : (jac (reflect f) (flipY m)).1.2= -(jac f m).1.2 := by
  simp [jac,reflect,flipY]
  ring

theorem mirror_mark (he : vel f m=0) : vel (reflect f) (flipY m)=0 := by
  unfold vel at *
  rw [reflect_hom,he,flipY_zero]

def reverseY (z : Coeff × Plane) := (reflect z.1,flipY z.2)
theorem reverseY_cont : Continuous reverseY := by
  have hv : Continuous flipY := by unfold flipY;fun_prop
  exact (reflect_cont.comp continuous_fst).prodMk (hv.comp continuous_snd)

theorem mirror_fired (hz : (f,m)∈fired) (ha : 0<(jac f m).1.2) : reverseY (f,m)∈Bautin.Lane := by
  change Hopf.Steps 1 0 (reflect f,flipY m) ∧ reflect f∈U ∧
    (jac (reflect f) (flipY m)).1.2<0 ∧ 3≤(sizes (reflect f) (flipY m)).2
  refine ⟨⟨mirror_mark _ _ hz.1.1,?_⟩,(reflect_U f).mpr hz.2.1,?_,?_⟩
  · rw [reflect_tr];exact hz.1.2
  · rw [mirror_jac];exact neg_neg_of_pos ha
  rw [←sizes_reflect]
  exact hz.2.2

theorem mirror_cleared (hz : Hopf.SimpleMark f m) (ha : 0<(jac f m).1.2)
    (h₁ : Hopf.first f m=0) (h₂ : Hopf.second f m=0) (h₃ : Hopf.third f m<0) :
    reverseY (f,m)∈Bautin.Cleared := by
  refine ⟨⟨mirror_mark _ _ hz.zero,?_,?_,?_,?_,?_,?_,
     Bautin.push_good (mirror_push f) ⟨hz.infinite,hz.simple⟩⟩,?_⟩
  · simpa only [reverseY,reflect_tr] using hz.trace
  · simpa only [reverseY,reflect_det] using hz.positive
  · simpa only [reverseY,mirror_jac] using neg_neg_of_pos ha
  · simpa only [reverseY,Hopf.first,mirror_mode] using h₁
  · simpa only [reverseY,Hopf.second,mirror_mode] using h₂
  · simpa only [reverseY,Hopf.third,mirror_mode] using h₃
  intro hc
  have hh := (reflect_frame (reflect f)).carry_circuit hc
  rw [reflect_twice] at hh
  exact hz.nocircuit hh

theorem reflected_path {g : Coeff} (h : JoinedIn U f g) : JoinedIn U (reflect f) (reflect g) :=
  (h.map reflect_cont.continuousOn).mono (by rintro _ ⟨k,hk,rfl⟩;exact (reflect_U k).mpr hk)

theorem ascending (p : Params) (m : Plane) (hm : 0<m.2) : 0<(jac (model p) m).1.2 := by
  simpa [model,jac] using hm

theorem reached {p : Params} {m : Plane} {x : U} (hp : OneSide p) (s : Stack p m)
    (hjoin : JoinedIn U x.val (reflect (model p))) : ConnectedComponents.mk x∈Bautin.attached := by
  obtain ⟨h⟩ := maximize hp s (min_le_right (3*p.C) p.e)
  obtain ⟨hs,h₁,h₂,h₃⟩ := h.septic hp (min_le_left _ _)
  apply Bautin.attached_of_reach (mirror_cleared _ _ hs (ascending _ _ h.upper) h₁ h₂ h₃)
  apply mem_closure_of_tendsto ((reverseY_cont.tendsto _).comp h.lands)
  apply Eventually.of_forall
  intro n
  exact ⟨mirror_fired _ _ ((h.nests n).fired (h.mirror n hp)) (ascending _ _ (h.nests n).low.pos),
    hjoin.trans (reflected_path _ (h.members n).2.2.1)⟩

end Chambers.Ascend
