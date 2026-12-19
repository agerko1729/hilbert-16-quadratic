import AscendDuneWoolWeave261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D
namespace Arch
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Params)
open Channel (Drag Hitch)
open Bautin.Sky (Mismatch)
variable {v:Shelf.Site}

open FourCycles.One (largeRadius index)
variable {a b:ℝ}

open Dune.Course (Lift Track pace power coeff transport)
variable {g:ℝ→Params} {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}

namespace Wool

theorem Bud.rise (h:Bud f p) (hs:Side p) (ht:p.β≤t):
    Bud f (point p p.A t) ∨ ∃x∈Ioc p.β t,Grows f (point p p.A) p.β x ∧ ∃r,Hook f (point p p.A x) r:=by
  let g:=point p p.A
  have hp:=h.1.1
  have hS:=hp.toSun
  have hg:Bud f (g p.β):=by simpa [g,self hp.toWeak.rest]
  apply hg.or_hook ht
  · intro x _
    have he:(fun u=>Ascend.score (g u))=fun u=>(p.q*p.A-p.k)*u+p.k*(1+p.A)^2*p.θ:=by
      funext u;unfold Ascend.score g;rw [(zeros hS hS.pos).2];rfl
    refine ⟨?_,by simp [g,chart],?_⟩
    · simp only [g,recorded,chart];fun_prop
    rw [he];fun_prop
  intro x hx _
  refine ⟨⟨above hp.toGood hp.pole hp.angle hx.1.le,hp.angle,(zeros hS hS.pos).1,hs⟩,?_⟩
  obtain ⟨u,hu,m,z,w⟩:=Channel.hot h.2 hp.toWeak.rest (mul_pos hp.pos (sub_pos.mpr hx.1))
  exact w.heat_back hp.angle (rose hp.toWeak.rest hx.1 hu.2)

theorem width_falls (h:Sun p) (ht:p.θ<p.β) (he:room p p.A≠0):
    StrictAntiOn (width p) (Ioo 0 (port p)):=by
  apply strictAntiOn_of_deriv_neg (convex_Ioo ..) (fun _ hx=>(regular h hx.1).continuousWithinAt)
  intro x hw
  have hx:=interior_subset hw
  have hr:0<room p x:=(room_id h x).trans_gt (mul_pos h.k_pos (sub_pos.mpr hx.2))
  have hy:p.θ<width p x:=lt_add_of_pos_right _ (mul_pos (div_pos (sub_pos.mpr ht) (unit_pos he)) (unit_pos hr.ne'))
  rw [(rateD h hx.1 hr.ne').deriv]
  exact mul_neg_of_pos_of_neg (div_pos (add_pos zero_lt_one hx.1) hr)
    (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h.k_pos (sub_neg.mpr hy)) hx.1)
def ratioB (p:Params) (z:Plane) (x:ℝ):=p.θ+(z.2-p.θ)/unit p z.1*unit p x
theorem ratioB_eq (h:Sun p) {z:Plane} (hz:0<z.1):width (point p z.1 z.2)=ratioB p z:=by
  funext x
  unfold width;rw [(zeros h hz).2];rfl
theorem unit_reg (h:Sun p) (hx:0<x):ContinuousAt (unit p) x:=by
  have hp:=h.left
  have hr:Continuous (wave p):=by unfold wave room;fun_prop
  have hs:ContinuousAt (fun x=>wave p x^(1/(1+p.q):ℝ)) x:=hr.continuousAt.rpow_const (.inr (by positivity))
  unfold unit;fun_prop (disch:=positivity)
theorem ratioB_reg (h:Sun p) {z:Plane} (hz:z.1∈Ioo 0 (port p)) (hx:0<x):
    ContinuousAt (fun w:Plane×ℝ=>ratioB p w.1 w.2) (z,x):=by
  have hr:0<room p z.1:=(room_id h z.1).trans_gt (mul_pos h.k_pos (sub_pos.mpr hz.2))
  have hu:=unit_pos hr.ne'
  have hc:ContinuousAt (fun w:Plane×ℝ=>unit p w.1.1) (z,x):=
    (unit_reg h hz.1).comp (x:=(z,x)) (f:=fun w:Plane×ℝ=>w.1.1) continuousAt_fst.fst
  have hd:ContinuousAt (fun w:Plane×ℝ=>unit p w.2) (z,x):=
    (unit_reg h hx).comp (x:=(z,x)) (f:=fun w:Plane×ℝ=>w.2) continuousAt_snd
  unfold ratioB;fun_prop (disch:=dsimp;positivity)
end Wool
end Arch

end Chambers.Ascend.Dune
