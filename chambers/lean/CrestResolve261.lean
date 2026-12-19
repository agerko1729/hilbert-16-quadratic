import CrestDivide261
import CrestBeyond261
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
open Ascend.Basin.Turn
open FourCycles (Surrounds launch)
open FourCycles.One.Stable (Cross)
open ChamberFlightRadius (euclid diameterPair)
variable {m:Plane} {J:ℝ}
open scoped ContDiff
variable {k:Coeff}
namespace Transfer
variable {U:Plane→ℝ} {α:ℝ}

def row (U:Plane→ℝ) (s z:Plane):Plane:=
  (RootsChart.cut (fun p:Plane=>U (p.2,p.1)) (fun _=>s.1) (z.2,z.1),
   RootsChart.cut U (fun _=>s.2) (s.1,z.2))
theorem unrow (h:U s=0) (z:Plane):
    U z=(row U s z).1*(z.1-s.1)+(row U s z).2*(z.2-s.2):=by
  have he:=RootsChart.uncut (fun p:Plane=>U (p.2,p.1)) (z.2,z.1) s.1
  have hg:=RootsChart.uncut U (s.1,z.2) s.2
  change U z=U (s.1,z.2)+(z.1-s.1)*(row U s z).1 at he
  change U (s.1,z.2)=U s+(z.2-s.2)*(row U s z).2 at hg
  rw [he,hg,h];ring
theorem row_diff (hr:∀z:Plane,α<z.2 → ContDiffAt ℝ 2 U z) (hs:α<s.2) (hz:α<z.2):
    ContDiffAt ℝ 1 (row U s) z:=by
  have hk (v:Plane) (h:α<v.1):ContDiffAt ℝ 2 (fun p:Plane=>U (p.2,p.1)) v:=
    (hr (v.2,v.1) h).comp v (contDiffAt_snd.prodMk contDiffAt_fst)
  have h₁:=RootsChart.cut_one (u:=s.1) (hk (z.2,z.1) hz) (hk (z.2,s.1) hz)
  have h₂:=RootsChart.cut_one (u:=s.2) (hr (s.1,z.2) hz) (hr s hs)
  exact (h₁.comp z (contDiffAt_snd.prodMk contDiffAt_fst)).prodMk
    (h₂.comp z (contDiffAt_const.prodMk contDiffAt_snd))

def mat (f:Coeff) (s z:Plane):Matrix2:=jac f ((1/2:ℝ) • (z+s))
def key (f:Coeff) (s z:Plane):=determinant (mat f s z)
def Jvec (x:Plane):Plane:=(x.2,-x.1)
def weight (f:Coeff) (s z:Plane):=(key f s z)^2+Affine.sq (vel f z)
def solve (f:Coeff) (U:Plane→ℝ) (s z:Plane):Plane:=(weight f s z)⁻¹ •
  (key f s z • act (mat f s z) (Jvec (row U s z)) + U z • Jvec (vel f z))
theorem mean (he:vel f s=0) (x:Plane):vel f x=act (mat f s x) (x-s):=by
  rw [←sub_zero (vel f x),←he]
  apply Prod.ext <;> simp [mat,act,jac,vel,hom] <;>ring
theorem active (hs:det f s≠0) (he:vel f z≠0 ∨ z=s):0<weight f s z:=by
  unfold weight
  rcases he with he|rfl
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos he)
  rw [key,mat,show (1/2:ℝ) • (z+z)=z by module,determinant_jac]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hs) (by unfold Affine.sq;positivity)
theorem solved (he:vel f s=0) (h:U s=0) (hz:weight f s z≠0):
    wedge (solve f U s z) (vel f z)=U z:=by
  have ht:wedge (act (mat f s z) (Jvec (row U s z))) (vel f z)=key f s z*U z:=by
    rw [mean he z,unrow h z]
    simp [wedge,key,determinant,Jvec,act];ring
  have hv:wedge (solve f U s z) (vel f z)=
      (weight f s z)⁻¹*(key f s z*wedge (act (mat f s z) (Jvec (row U s z))) (vel f z)+
      U z*Affine.sq (vel f z)):=by simp [solve,wedge,Jvec,Affine.sq];ring
  rw [hv,ht]
  calc
    _=(weight f s z)⁻¹*(weight f s z*U z):=by unfold weight;ring
    _=U z:=inv_mul_cancel_left₀ hz _
end Transfer
end Chambers.Crest