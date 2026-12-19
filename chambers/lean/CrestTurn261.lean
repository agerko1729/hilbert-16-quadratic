import LagBarrier261
import StrandMarch261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Crest
open FourCycles (Params Loop)
open Ascend.Basin (Area Patch code form)
open Chambers.Affine
variable {p:Params} {s z:Plane} {L:Loop p.field} {M:ℝ}
open Wheel Strand.March
variable {f:Coeff} {x:Plane} {G:Set Plane} {r:ℝ}

theorem travels (hp:(field f).PeriodicOrbit G) (hx:x∈G) (t:ℝ):
    Strand.March.go f x t∈G:=by
  obtain ⟨z,T,hz,hh⟩:=Lift.of_periodic (f:=f) hp
  obtain ⟨s,hs⟩:=hh.symm ▸ (mem_image_of_mem Lift.up hx)
  have he:Strand.March.drive f x 0=z (0+s):=by rw [zero_add,hs,Strand.March.start]
  have ht:=(Strand.March.solution f x).unique (hz.toTrajectory.solution.shift s) he
  obtain ⟨y,hy,he⟩:=hh ▸ mem_range_self (t+s)
  rw [Strand.March.go,ht,show (fun t=>z (t+s)) t=Lift.up y from he.symm,Lift.affine_up];exact hy


def Turns (f:Coeff) (x:Plane):=∀ t:ℝ,0≤spin f (go f x t)
theorem turns (hg:(field f).PeriodicOrbit G) (hw:Guard f G) (hx:x∈G):Turns f x:=
  fun t=>(hw.rim_spin hg (travels hg hx t)).le
theorem closed_turns : IsClosed {w:Coeff×Plane | Turns w.1 w.2}:=by
  unfold Turns
  rw [ofPred_forall]
  apply isClosed_iInter;intro t
  have h1:Continuous (fun w:Coeff×Plane=>(w,t)):=continuous_id.prodMk continuous_const
  have hc:=Strand.March.regular.comp h1
  change Continuous (fun w:Coeff×Plane=>go w.1 w.2 t) at hc
  have hk:Continuous (fun w:Coeff×Plane=>spin w.1 w.2):=by unfold spin wedge vel hom;fun_prop
  have hj:=hk.comp (continuous_fst.prodMk hc)
  change Continuous (fun w:Coeff×Plane=>spin w.1 (go w.1 w.2 t)) at hj
  exact isClosed_le continuous_const hj
theorem Turns.weak (h:Turns f x):0≤spin f x:=by simpa using h 0
theorem Turns.angle (h:Turns f x) (hr:Rotor f) (hv:vel f x≠0):0<spin f x:=by
  apply lt_of_le_of_ne h.weak;intro hn
  have hh:spin f (go f x 0)=0:=by rw [zero,←hn]
  have hm:IsLocalMin (fun t=>spin f (go f x t)) 0:=.of_forall fun t=>hh.le.trans (h t)
  exact stopped hr (moving hv) (positive ..) hh hm.deriv_eq_zero
theorem Turns.radial (h:Turns f x) (hr:Rotor f) (hu:r∈Icc 0 1) (hz:r • x≠0)
    (he:spin f (r • x)≤0):r=1 ∧ vel f x=0:=by
  have hy:0<r:=lt_of_le_of_ne hu.1 fun ht=>hz (by rw [←ht,zero_smul])
  have hn:x≠0:=fun ht=>hz (by rw [ht,smul_zero])
  have hl:r=1:=le_antisymm hu.2 (le_of_not_gt fun ht=>he.not_gt (hr.inner hn h.weak ⟨hy,ht⟩))
  rw [hl,one_smul] at he
  exact ⟨hl,by_contra fun hv=>he.not_gt (h.angle hr hv)⟩
end Chambers.Crest