import AscendDunePlateauRate261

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
theorem angle_eq (p:Params) (s:ℝ):(point p s).θ=chi p s:=by
  unfold Params.θ
  simp only [point,site,Arch.chart,Shelf.form,sky,Params.θ,Params.k];ring
theorem site_record (p:Params) (s:ℝ):codeP (point p s)=site p s:=Shelf.record _
namespace Head
variable (h:Head p)
include h
theorem anti:AntitoneOn (chi p) (Ici p.A):=by
  have hd t (ht:p.A≤t):=chiD (h.pos.trans_le ht) (h.here ht) h.toSun.k_pos
  exact antitoneOn_of_deriv_nonpos (convex_Ici _) (fun t ht=>(hd t ht).continuousAt.continuousWithinAt)
    (fun t ht=>(hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht=>(hd t (interior_subset ht)).deriv.trans_le (h.negative (interior_subset ht)).le)
theorem tie:chi p (idx p)=0:=by unfold chi FourCycles.One.index;rw [mul_div_cancel₀ _ h.left.ne'];ring
theorem strict (hs:s∈Ico p.A (idx p)):0<(point p s).θ:=by
  rw [angle_eq]
  have hv:=h.pos.trans_le hs.1
  have hk:=h.toSun.k_pos
  have hw:0<p.k-p.q*s:=by linarith only [(lt_div_iff₀ h.left).mp hs.2]
  exact div_pos (mul_pos (h.depth_pos _) hw) (by positivity)
theorem nonneg (hs:s∈Icc p.A (idx p)):0≤chi p s:=by
  rw [←h.tie]
  exact h.anti hs.1 h.length hs.2
theorem region (hs:s∈Icc p.A (idx p)):Sun (sky p s):=by
  have ht:=h.anti (mem_Ici.mpr le_rfl) hs.1 hs.1
  rw [h.chi_same] at ht
  refine ⟨h.pos,h.left,h.right,show p.C-p.θ+chi p s<0 by linarith only [h.down,ht],?_⟩
  change 0<1+4*p.k*(p.C-p.θ+chi p s)
  have hq:=h.left
  have hk:=h.toSun.k_pos
  have he:1+4*p.k*(p.C-p.θ)=1/(1+2*p.q)^2:=by unfold Params.θ;field_simp;ring
  have hh:0<1/(1+2*p.q)^2:=by positivity
  linarith only [he,hh,mul_nonneg hk.le (h.nonneg hs)]
theorem beta (hs:s∈Icc p.A (idx p)):(point p s).β=depth p s:=
  (Arch.zeros (h.region hs) (h.pos.trans_le hs.1)).2
theorem path (hs:s∈Icc p.A (idx p)):Head (point p s):=by
  have hs':=h.pos.trans_le hs.1
  have hk:=h.toSun.k_pos
  have hh:=h.region hs
  refine ⟨Arch.sun hh hs',(Arch.zeros hh hs').1,(h.beta hs).trans_gt (h.depth_pos s),?_,
    (angle_eq ..).trans_ge (h.nonneg hs),h.high,h.height hs.1⟩
  rw [Ascend.score,h.beta hs,angle_eq]
  change (p.q*s-p.k)*depth p s+p.k*(1+s)^2*chi p s=0
  unfold chi;field_simp;ring
theorem eligible (hg:Good (point p (idx p))):Arch.Twig.Tie.Eligible true (point p (idx p)):=by
  refine ⟨hg,(h.path ⟨h.length,le_rfl⟩).zero,(angle_eq ..).trans h.tie,rfl,?_⟩
  change 3*p.q-1<0;linarith only [h.high]
end Head
end Plateau

end Chambers.Ascend.Dune
