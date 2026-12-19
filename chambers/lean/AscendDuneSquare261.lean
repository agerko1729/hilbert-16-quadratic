import AscendDuneSmooth261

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
variable {c : Params} {z : Plane} {b : Bool}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}
open Duets (Limits Free Stem)
variable {R : ℝ}

namespace Stream
variable {t l:ℝ}
def square (c:Params) (l t:ℝ) : Params:={c with C:=c.C-t,e:=c.e+2*l*t,j:=c.j-l^2*t}
@[simp] theorem initial (c:Params) (l:ℝ):square c l 0=c:=by simp [square]
theorem direction (c:Params) (l t:ℝ):(square c l t).θ=c.θ-t:=by
  unfold square Params.θ Params.k;dsimp;ring
theorem impact (c:Params) (l t y:ℝ):(square c l t).R y=c.R y-t*(y-l)^2:=by
  unfold square Params.R Params.xNull;dsimp;ring
theorem lower (c:Params) (l:ℝ) (ht:0≤t) : Lower c (square c l t):=by
  refine ⟨rfl,rfl,?_⟩
  intro y _
  dsimp [square];linarith only [mul_nonneg ht (sq_nonneg (y-l))]
theorem shift (h:Sun c) (l t:ℝ) :
    (square c l t).α+(square c l t).β=c.α+c.β+t*(c.A-2*l-1):=by
  have ha:=h.pos
  unfold Params.α Params.β
  rw [impact,impact]
  simp only [square];field_simp;ring
theorem sun (h:Sun c) (d:Params) (hq:d.q=c.q) (ha:d.A=c.A) (hc:d.C≤c.C) (ht:0≤d.θ):Sun d:=by
  have hq':0<d.q:=hq.symm ▸ h.left
  have hk:0<d.k:=by unfold Params.k;rw [hq];exact h.k_pos
  refine ⟨ha.symm ▸ h.pos,hq',hq.symm ▸ h.right,hc.trans_lt h.down,?_⟩
  have he:1+4*d.k*d.C=4*d.k*d.θ+1/(1+2*d.q)^2:=by unfold Params.θ;field_simp;ring
  rw [he];positivity
theorem Trim.shift (h:Trim c) (hl:l≤c.A) (ht:t∈Icc 0 c.θ) (hs:t*(c.A-l)^2≤c.R c.A) :
    Trim (square c l t):=by
  have hc:=direction c l t
  have hn:0≤(square c l t).θ:=by rw [hc];exact sub_nonneg.mpr ht.2
  have hr:=sun h.toSun (square c l t) rfl rfl (sub_le_self _ ht.1) hn
  have hi:=Stream.shift h.toSun l t
  have ha:=h.pos
  have he:=sub_nonneg.mpr hl
  have hlt:=mul_nonneg he ht.1
  refine ⟨⟨hr,hn,?_,?_⟩,?_⟩
  · unfold Params.α
    change -(square c l t).R c.A/(1+c.A)≤0
    rw [impact];exact div_nonpos_of_nonpos_of_nonneg (by linarith only [hs]) (by positivity)
  · rw [hc,hi];change (c.θ-t)*(1+c.A)<_
    linarith only [h.margin,hlt]
  intro ht'
  obtain ⟨hb,hg⟩:=h.focal ht'
  refine ⟨hb,?_⟩
  have hw:gauge (square c l t)=gauge c+t*c.A*(1+c.A)+2*W₁ c*((c.A-l)*t):=by
    unfold gauge;rw [hc,hi]
    unfold square W₁ Params.k;dsimp;ring
  rw [hw]
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hg (mul_nonneg (mul_nonneg ht.1 ha.le) (by positivity))) (by positivity)
theorem route (c:Params) (l:ℝ):Continuous (fun t=>codeP (square c l t)):=by
  dsimp [Shelf.code,square,Ascend.height,base,Ascend.ceiling,Params.t];fun_prop
end Stream

end Chambers.Ascend.Dune
