import SkiesIntegral261
import SctExpel261
import TestChange261

/-! From the physical divergence integral to the derivative of
any local Poincaré return and a one-orbit bound throughout the nest. -/
open Set Filter Function
noncomputable section
namespace Chambers.Skies
open FourCycles FourCycles.Perko.Chart FourCycles.Response
variable {c : Perko.Chart} {m : Plane}

theorem Model.signed (b : Model c) (hm : 0 < m.2)
    (h : ∀ K, c.field.PeriodicOrbit K → Surrounds K m →
      c.field.trace m<0 ∧ poly c (-b.q)<0 ∧ 0<poly c b.w ∧ ∀ z ∈ K, b.right z.2⁻¹) :
    Tests.Signed c.field m (-1) := by
  have he : Sct.Expels c.field m := by
    intro K hK P t hP
    obtain ⟨_,hb,hw,hG⟩ := h K hP.1 hK
    obtain ⟨T,hT,z,hz,hper,hΓ,hno,hd⟩ := hP.multiplier
    let L : Loop c.field := ⟨z,hz,⟨T/2,0,hno _ ⟨by linarith,by linarith⟩⟩,T,hT,hper⟩
    have hu (x : ℝ) : b.right (L.z x).2⁻¹ := hG _ (hΓ ▸ mem_range_self x)
    obtain ⟨r⟩ := visits L (fun x => inv_pos.mp (hu x).1) hno
    have hv := (hu (r.u r.h)).2
    rw [r.uy _ (right_mem_Icc.mpr r.lh.le)] at hv
    rw [hd,Real.one_lt_exp_iff]
    exact b.integrated r hv hb hw
  refine ⟨he.subsingle hm,fun K hp hs => ⟨?_,?_⟩⟩
  · linarith only [(h K hp hs).1]
  intro P x hP
  linarith only [he K hs P x hP]

def turned (c : Perko.Chart) : Perko.Chart := ⟨c.q,c.B,c.C,-c.d,-c.e,c.j,c.g⟩
def turnM : Perko.Mat := ⟨-1,0,0,-1⟩
theorem turn_nz : turnM.det ≠ 0 := by norm_num [turnM,Perko.Mat.det]

def turnChange (c : Perko.Chart) : Conjugacy c.field (turned c).field where
  map := turnM.affine turn_nz 0
  scale := -1
  nz := by norm_num
  df z := (turnM.affine_deriv turn_nz 0 z).differentiableAt
  db := turnM.affine_symm_diff turn_nz 0
  velocity z := by
    rw [(turnM.affine_deriv turn_nz 0 z).fderiv,neg_one_smul]
    change (turned c).field.eval (turnM.apply z + 0) = -turnM.apply (c.field.eval z)
    apply Prod.ext <;> dsimp [turned,Perko.Chart.field,turnM,Perko.Mat.apply,Field.eval,Poly.eval] <;> ring

theorem turn_apply (c : Perko.Chart) (z : Plane) : (turnChange c).map z = -z := by
  change turnM.apply z + 0 = _
  ext <;> simp [turnM,Perko.Mat.apply]

theorem turn_trace (c : Perko.Chart) (z : Plane) : (turned c).field.trace (-z)=-c.field.trace z := by
  dsimp [turned,Perko.Chart.field,Field.trace,Poly.dx,Poly.dy]
  ring

theorem turn_signed (hs : Tests.Signed (turned c).field (-m) (-1)) : Tests.Signed c.field m 1 := by
  have hc : ContDiff ℝ 3 (turnChange c).map := by
    have he : ((turnChange c).map : Plane → Plane) = fun z => -z := funext (turn_apply c)
    rw [he];fun_prop
  have ht : (turned c).field.trace ((turnChange c).map m)=(turnChange c).scale*c.field.trace m := by
    rw [turn_apply,turn_trace];exact (neg_one_mul _).symm
  rw [←turn_apply c m] at hs
  simpa only [show (turnChange c).scale= -1 from rfl,neg_mul_neg,one_mul] using hs.pull (turnChange c) hc ht

end Chambers.Skies
