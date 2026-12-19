import AscendDuneKnobCore261
import AscendDuneKnobGuide261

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

namespace Arc
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
variable {b:Positive.Profile} {E:ℝ}

open FourCycles.Variation (κ)
open Motion (col Q)
open Joint (loc)

namespace Loom
open Knit (Key put key)
variable {u w:Shelf.Site} {D:Shelf.Site→ℝ}

namespace Stitch
open Ends (Border)
local notation "bp"=>Ascend.base
local notation "turn"=>Channel.turn
local notation "duration"=>Channel.duration
variable {i :ℝ}

namespace Knob
open scoped ContDiff
open FlatSheet (axis coords signs Mark)
open Shelf (grade label forcing)
variable (a:Mark p) (H:Signed (field (model p)) (vertex p)) {u:Point}
local notation "oP" => Joint.loc

variable {a H} {b:ℝ}
theorem kick (j:Guide (E:=E) a H b u) (h:∀ᶠv in 𝓝 u,Isles a H v) (ht:Bend (fit p u.2) m u.1)
    (k:Thread (fit p u.2) m):col k.val (lead (fit p u.2) b) u<0:=by
  let d:=lead (fit p u.2) b
  have hh:=thread_eq h ht.edge.ray.pos ht.edge.pos k
  have hu:=h.self_of_nhds
  let g:=fun t:ℝ=>u+t • d
  have he:g 0=u:=by simp [g]
  have hg:HasDerivAt g d 0:=by simpa [g] using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add u
  have hv:HasDerivAt (normGap a H ∘ g) (col (normGap a H) d u) 0:=
    hu.smooth.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ hg he.symm
  have hD:HasDerivAt (fun t=>(g t).1) d.1 0:=hg.fst
  have hV:HasDerivAt (k.val ∘ g) (col k.val d u) 0:=
    (k.reg ht.edge.ray ht.edge.zero).1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ hg he.symm
  have hT:Tendsto g (𝓝 0) (𝓝 u):=by simpa [he] using hg.continuousAt.tendsto
  have hJ:=hV.unique ((hD.fun_mul hv).congr_of_eventuallyEq (hT.eventually hh))
  simp only [Function.comp_apply,he,hu.hit ht.edge,mul_zero,zero_add] at hJ
  exact hJ.trans_lt (mul_neg_of_pos_of_neg ht.edge.ray.pos j.force)

theorem openP (j:Guide (E:=E) a H b u) (h:∀ᶠv in 𝓝 u,Isles a H v) (ht:Bend (fit p u.2) m u.1)
    (k:Thread (fit p u.2) m) (hf:Flight (fit p u.2).flipped):
    Wall.Opens (fit p u.2) (pressure (fit p u.2) k.val u.1 (-1/(fit p u.2).direction.A) (-b*Shelf.scale p (A u))).2:=by
  let q:=fit p u.2
  let s:= -1/q.direction.A
  let t:= -b*Shelf.scale p (A u)
  let V:=s • Joint.pure q+t • shear
  let d:Base:=(pressure q k.val u.1 s t).2
  have hA:=source ht
  have hz:0<col k.val bias u:=k.push (sky ht.side) ht.edge ht.flat (Load.light _ 0 1 (by simp))
  obtain ⟨_,hB⟩:=ht.toRed.box ht.side ht.beta.le
  have hQ:1/2<q.q:=(Wall.force ht.side hB hf ht.toRed).1.qpos
  have hC:lead q b=V-(s*b₀ q) • bias:=by
    change ((0,s • Bautin.Sky.Press.V q):Point)+t • shear=_
    ext <;> simp [V,Joint.pure,bias,shear,Bautin.Sky.Press.V] <;> ring
  have hG:col k.val V u/col k.val bias u<s*b₀ q:=by
    apply (div_lt_iff₀ hz).mpr
    have he:=kick j h ht k
    rw [hC] at he
    simp only [col,map_sub,map_smul,smul_eq_mul] at he
    exact sub_neg.mp he
  have he:d=(s*q.direction.A,s*q.direction.e+t,s*q.direction.j-col k.val V u/col k.val bias u):=by
    change (V-(col k.val V u/col k.val bias u) • bias).2=_
    generalize col k.val V u/col k.val bias u=r
    simp [V,Joint.pure,bias,shear]
  have hP:Wall.pace q d=s:=by rw [Wall.pace,he];exact mul_div_cancel_right₀ _ hA.ne'
  change Wall.Opens q d
  refine ⟨hQ,hA,Wall.negative_rate ht.side ht.toRed,?_,?_⟩
  · rw [Wall.cost,Wall.liftE,hP,he]
    have hh: -κ q*q.q^2*s=κ q*p.q^2/q.direction.A:=by
      change -κ q*p.q^2*s=_
      unfold s;ring
    rw [hh]
    have hK:=j.keep
    change 0<min 0 (κ q*p.q^2/q.direction.A)+q.A*(b*Shelf.scale p (A u)) at hK
    unfold t;linarith only [hK]
  rw [Wall.liftJ,hP,he]
  linarith only [hG]

end Knob

end Stitch
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
