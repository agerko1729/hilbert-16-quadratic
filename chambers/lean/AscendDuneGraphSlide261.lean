import AscendDuneGraphWide261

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
namespace Stream.Graph
open Bautin.Sky (Lee off dip res)
variable {t l s:ℝ}
local notation "dip" => Bautin.Sky.dip

def slide (c:Params) (t:ℝ) : Params:={c with C:=c.C-t,e:=c.e+(c.A-1)*t,j:=c.j+c.A*t}
namespace Slide
@[simp] theorem initial (c:Params):slide c 0=c:=by simp [slide]
theorem again (c:Params) (s t:ℝ) :slide (slide c s) t=slide c (s+t):=by
  unfold slide;dsimp;congr 1 <;> ring
theorem direction (c:Params) (t:ℝ):(slide c t).θ=c.θ-t:=by
  unfold slide Params.θ Params.k;dsimp;ring
theorem impact (c:Params) (t y:ℝ):(slide c t).R y=c.R y-t*(y-c.A)*(1+y):=by
  unfold slide Params.R Params.xNull;dsimp;ring
theorem shift (c:Params) (t:ℝ) :
    (slide c t).α=c.α ∧ (slide c t).β=c.β:=by
  change -(slide c t).R c.A/(1+c.A)=_ ∧ (slide c t).R (-1)/(1+c.A)=_
  simp [impact,Params.α,Params.β]
theorem moved (h:Land f c) (hw:Wide c) (ht:t∈Icc 0 c.θ) :
    Trim (slide c t) ∧ Good (slide c t) ∧ Wide (slide c t):=by
  have hc:=direction c t
  have hn:0≤(slide c t).θ:=by rw [hc];exact sub_nonneg.mpr ht.2
  have hr:=sun h.toSun (slide c t) rfl rfl (sub_le_self _ ht.1) hn
  obtain ⟨ha,hb⟩:=shift c t
  have hv:1≤c.A:=(sub_pos.mp hw.wm).le
  have hh:Trim (slide c t):=by
    refine ⟨⟨hr,hn,ha.trans_le h.trace,?_⟩,fun hi=>(hv.not_gt hi).elim⟩
    rw [hc,ha,hb];change (c.θ-t)*(1+c.A)<_
    exact (mul_le_mul_of_nonneg_right (sub_le_self _ ht.1) (add_pos zero_lt_one h.pos).le).trans_lt h.margin
  have hr:Exit (slide c t):=by
    intro y hy hy'
    rw [impact]
    exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos ht.1 (sub_nonpos.mpr (hy'.trans h.pos).le))
      (by linarith only [hy])).trans_lt (h.rear_test _ hy hy'))
  have hg:=hh.bay (hh.toCourse.entry (wide hh.toSun hv)) hr
  exact ⟨hh,hg,hg.rest (ha.trans hw.pole),hw.small,hw.large⟩
theorem route (c:Params):Continuous (fun t=>codeP (slide c t)):=by
  dsimp [Shelf.code,slide,Ascend.height,base,Ascend.ceiling,Params.t];fun_prop
end Slide
end Stream.Graph

end Chambers.Ascend.Dune
