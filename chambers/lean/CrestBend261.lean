import CrestCross261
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

structure Bend where
  B:Plane→Plane
  cont:Continuous B
  zero:B 0=0
  K:Set Plane
  compact:IsCompact K
  still:∀ x,x∉K → B x=0
namespace Bend
variable (d:Bend)
def R (t:ℝ) (z:Plane):= z+t • d.B z
theorem contR:Continuous (fun w:ℝ×Plane=>d.R w.1 w.2):=
  continuous_snd.add (continuous_fst.smul (d.cont.comp continuous_snd))
@[simp] theorem R0 (x:Plane):d.R 0 x=x:=by simp [R]
theorem pre {t:ℝ} {S:Set Plane} (h:d.R t x∈S):x∈S∪d.K:=by
  by_cases hx:x∈d.K
  · exact .inr hx
  exact .inl (by simpa [R,d.still _ hx] using h)
def stretch (t:ℝ):Deform where
  R:=d.R t
  zero:=by simp [R,d.zero]
  contR:=by unfold R;exact continuous_id.add (d.cont.const_smul t)
  proper S h:=by
    have hc:Continuous (d.R t):=by unfold R;exact continuous_id.add (d.cont.const_smul t)
    exact (h.union d.compact).of_isClosed_subset (h.isClosed.preimage hc) fun _ h=>d.pre h
def slide (g k:Coeff) (t:ℝ) (x:Plane):Plane:=
  vel k x-act (jac g x) (d.B x)-t • hom g (d.B x) 0
def effect (g k:Coeff) (t:ℝ) (x:Plane):Plane:=
  d.slide g k t x + fderiv ℝ d.B x (vel (g+t • k) x)
theorem vel_eq (g k:Coeff) (t:ℝ) (x:Plane):
    vel (g+t • k) x=vel g (d.R t x)+t • d.slide g k t x:=by
  apply Prod.ext <;> simp [vel,hom,jac,act,R,slide] <;>ring
theorem differential (hd:DifferentiableAt ℝ d.B x) (t:ℝ):
    HasFDerivAt (d.R t) (ContinuousLinearMap.id ℝ Plane +t • fderiv ℝ d.B x) x:=
  (hasFDerivAt_id x).add (hd.hasFDerivAt.const_smul t)
theorem lift (hd:DifferentiableAt ℝ d.B x) (g k:Coeff) (t:ℝ):
    fderiv ℝ (d.R t) x (vel (g+t • k) x) = vel g (d.R t x) + t • d.effect g k t x:=by
  rw [(d.differential hd t).fderiv,effect,smul_add,←add_assoc,←d.vel_eq]
  rfl
theorem outward {t:ℝ} {g k:Coeff} (hd:DifferentiableAt ℝ d.B x) (ht:0<t)
    (h:0<wedge (d.effect g k t x) (vel g (d.R t x))):
    DifferentiableAt ℝ (d.R t) x ∧ 0<wedge (fderiv ℝ (d.R t) x (vel (g+t • k) x)) (vel g (d.R t x)):=by
  refine ⟨(d.differential hd t).differentiableAt,?_⟩
  rw [d.lift hd];convert mul_pos ht h using 1; simp [wedge];ring
theorem axial {t v:ℝ} {g k:Coeff} (ht:0<t) (hv:vel (g+t • k) x=v • x)
    (ha:0≤spin g (d.R t x)) (hc:0<wedge (d.slide g k t x+v • d.B x) (vel g (d.R t x))): 0<v:=by
  have hw:v • d.R t x=vel g (d.R t x)+ t • (d.slide g k t x+v • d.B x):=by
    rw [smul_add,←add_assoc,←d.vel_eq,hv,R,smul_add,smul_comm v]
  have hh:=congrArg (fun y=>wedge y (vel g (d.R t x))) hw
  apply pos_of_mul_pos_left _ ha
  convert mul_pos ht hc using 1
  simp only [spin,wedge,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul] at hh ⊢
  linear_combination hh
end Bend
end Chambers.Crest