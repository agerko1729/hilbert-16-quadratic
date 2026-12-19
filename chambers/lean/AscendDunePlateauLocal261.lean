import AscendDunePlateauFlight261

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


namespace Plateau
open Arch.Arc
variable {p:Params} {a b t s:ℝ}
local notation "idx" => FourCycles.One.index

theorem Head.slight (h:Head p) (ha:a∈Ico p.A (idx p)) (hw:Good (point p a)):
    ∀ᶠt in 𝓝 a,Head (point p t):=by
  have hk:=h.toSun.k_pos
  have hg:Good (param (site p a)):=hw
  have hC:ContinuousAt (chi p) a:=(chiD (h.pos.trans_le ha.1) (h.here ha.1) hk).continuousAt
  have hb:0<chi p a:=(angle_eq ..).symm.trans_gt (h.strict ha)
  have hd:ContinuousAt (fun t:ℝ=>(1+2*p.q)*(1+t)) a:=by fun_prop
  filter_upwards [(h.steady ha.1).eventually hg.near,hC.eventually_mem (Ioi_mem_nhds hb),
    hd.eventually_mem (Ioi_mem_nhds (h.height ha.1))] with t w hc hs
  have hp:0<t:=w.pos
  have hr:Sun (sky p t):=⟨h.pos,h.left,h.right,w.down,w.gap⟩
  have hz:(point p t).α=0 ∧ (point p t).β=depth p t:=Arch.zeros hr hp
  refine ⟨w.toSun,hz.1,w.away,?_,(angle_eq ..).trans_ge hc.le,h.high,hs⟩
  rw [Ascend.score,hz.2,angle_eq]
  change (p.q*t-p.k)*depth p t+p.k*(1+t)^2*chi p t=0
  unfold chi;field_simp;ring
open Arch.Knit (Key)
local notation "home"=> (loc (point p a) 0,a)
namespace Platform
variable (j:Platform (point p a))

theorem trace_eq (h:Head p) (ha:a∈Ico p.A (idx p)):
    (fun t=>j.sail (loc (point p a) 0,t))=ᶠ[𝓝 a] site p:=by
  have ht:Tendsto (fun t:ℝ=>(site p t,0)) (𝓝 a) (𝓝 (codeP (point p a),(0:ℝ))):=by
    rw [site_record];exact ((h.steady ha.1).prodMk continuousAt_const).tendsto
  filter_upwards [ht.eventually j.fit,h.slight ha j.u.weak.toGood] with t hv hh
  rw [sail,Function.comp_apply,step_point]
  exact hv (Or.inl ⟨hh,rfl⟩)
theorem velocity (h:Head p) (ha:a∈Ico p.A (idx p)):
    j.vel home=scale (point p a) • Mesa.kick (point p a) (-1) (fall p a/scale (point p a)):=by
  have hd:=j.velD ((j.land_reg h ha.1).differentiableAt (by decide))
  have he:(fun t=>base (j.tide (loc (point p a) 0) t))=ᶠ[𝓝 a] (fun t=>base (point p t)):=by
    filter_upwards [j.trace_eq h ha] with t ht
    unfold tide;rw [ht];rfl
  exact hd.unique ((h.pathD (Ico_subset_Icc_self ha)).congr_of_eventuallyEq he)
end Platform
end Plateau

end Chambers.Ascend.Dune
