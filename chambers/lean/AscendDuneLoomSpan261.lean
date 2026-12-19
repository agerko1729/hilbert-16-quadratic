import AscendDuneLoomFold261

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

variable {a:Scene p m}
namespace Scene
variable (a:Scene p m)
def second:=col a.slope ray
theorem second_eq {v:Pair}(h:AnalyticAt ℝ a.gap v):
    iteratedDeriv 2 (Δ (param v.1) (a.mark v.1)) v.2=a.second v:=by
  have hs:AnalyticAt ℝ a.slope v:=Motion.col_reg h _
  have hc:ContinuousAt (fun t=>(v.1,t)) v.2:=continuousAt_const.prodMk continuousAt_id
  have he:(fun t=>a.slope (v.1,t))=ᶠ[𝓝 v.2] deriv (Δ (param v.1) (a.mark v.1)):=
    (hc.eventually h.eventually_analyticAt).mono (fun _ hh=>(a.slope_eq hh.differentiableAt).symm)
  rw [show 2=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,←he.deriv_eq]
  exact (hs.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq v.2 ((hasDerivAt_const v.2 v.1).prodMk (hasDerivAt_id' v.2)) rfl).deriv
theorem second_here (h:AnalyticAt ℝ a.gap (codeP p,x)):
    iteratedDeriv 2 (Δ p m) x=a.second (codeP p,x):=by simpa [a.point] using a.second_eq h
theorem nearby (j:Red p m x) (h:LargerSide p) (hb:0<p.β):
    ∀ᶠv:Pair in 𝓝 (codeP p,x),LargerSide (param v.1) ∧ 0<(param v.1).β ∧
      0<(param v.1).field.trace (a.mark v.1) ∧
      (a.gap v=0→Cross (param v.1) (a.mark v.1) v.2):=by
  have hp:0<((codeP p).1).1:=h.left
  have ha:=a.smooth.continuousAt
  have ht:ContinuousAt (fun v:Shelf.Site=>(param v).field.trace (a.mark v)) (codeP p):=by
    simp only [Shelf.form,Params.field,Field.trace,Poly.dx,Poly.dy];fun_prop (disch:=positivity)
  have hs:0<(param (codeP p)).field.trace (a.mark (codeP p)):=by simpa [a.point] using j.hot
  have hu:0<(a.mark (codeP p)).2:=a.point.symm ▸ j.edge.pos
  have he:=Shelf.valid (v:=codeP p) (by simpa using h) (by simpa using hb)
  filter_upwards [continuousAt_fst.eventually he,continuousAt_fst.eventually (ht.eventually_mem (Ioi_mem_nhds hs)),
    continuousAt_fst.eventually (ha.snd.eventually_mem (Ioi_mem_nhds hu)),continuousAt_fst.eventually a.solved,
    (a.reg (sky h) j.edge.ray j.edge.zero).2] with v hv ht hu hz hr
  exact ⟨hv.1,hv.2,ht,fun he=>⟨hz,hu,hr,sub_eq_zero.mp he⟩⟩
end Scene
namespace Fold
variable (k:Fold a x)
theorem nearby (h:Bend p m x):
    ∀ᶠw in 𝓝 (codeP p),k.value w=0→Bend (param w) (a.mark w) (k.turn w):=by
  have hD:AnalyticAt ℝ a.gap (codeP p,x):=(a.reg (sky h.side) h.edge.ray h.edge.zero).1
  have hd:AnalyticAt ℝ a.second (codeP p,x):=Motion.col_reg (Motion.col_reg hD ray) ray
  have he:a.second (codeP p,x)≠0:=(a.second_here hD).symm.trans_ne h.bent
  have hh:Tendsto k.pair (𝓝 (codeP p)) (𝓝 (codeP p,x)):=by simpa using k.pair_reg.continuousAt.tendsto
  filter_upwards [hh.eventually hD.eventually_analyticAt,hh.eventually (hd.continuousAt.eventually_ne he),
    hh.eventually (a.nearby h.toRed h.side h.beta),k.critical] with w hD he hs hn hz
  have ht:deriv (Δ (param w) (a.mark w)) (k.turn w)=0:=(a.slope_eq hD.differentiableAt).trans hn
  exact ⟨⟨hs.2.2.2 hz,ht.ge,hs.2.2.1⟩,hs.1,hs.2.1,ht,(a.second_eq hD).trans_ne he⟩
end Fold
end Loom
end Arc
end Arch

end Chambers.Ascend.Dune
