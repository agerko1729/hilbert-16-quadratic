import AscendDuneTerrain261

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

namespace Stream.Lowland
variable {t s l:ℝ}
variable (h:Initial c s)

def scale (c:Params) (s x:ℝ) :=Real.exp (Real.log (room c s x)/c.k)
def gap (c:Params) (s x:ℝ) := ((c.β-P c s)/scale c s s)*scale c s x
def beta (c:Params) (s x:ℝ) :=P₀ c s x+gap c s x
def E (c:Params) (s x:ℝ):=(C c s x+(1+c.q)*c.t^2)*(1-A c s x)-beta c s x
def chart (c:Params) (s x:ℝ):Shelf.Site:=((c.q,C c s x),A c s x,E c s x,0)
def line (c:Params) (s x:ℝ):Params:=param (chart c s x)
theorem shape (c:Params) (s x:ℝ) : (line c s x).θ=C c s x-c.C+c.θ:=angle_shift c s x
theorem output (c:Params) (s x:ℝ) (ht:Sun (ghost c s x)) :
    Sun (line c s x) ∧ (line c s x).α=0 ∧ (line c s x).β=beta c s x :=by
  have hu:Sun (line c s x):=⟨ht.pos,ht.left,ht.right,ht.down,ht.gap⟩
  have hh:(line c s x).α=0:=by
    unfold Params.α;rw [height_eq hu.range,line,Shelf.height_form];simp [chart]
  refine ⟨hu,hh,?_⟩
  have he:=(line c s x).interpolate_e hu.pos hu.range.2.2.2
  rw [hh,sub_zero] at he
  exact sub_right_inj.mp he.symm
namespace Initial
include h
theorem surplus (x:ℝ) : 0<gap c s x:=mul_pos (div_pos (sub_pos.mpr h.tall) (Real.exp_pos _)) (Real.exp_pos _)
theorem margin_start:beta c s s=c.β:=by
  unfold beta P₀ ghost gap
  rw [h.firstA,h.firstC,div_mul_cancel₀ _ (show scale c s s≠0 from (Real.exp_pos _).ne')]
  change P c s+(c.β-P c s)=_
  ring
theorem chart_start:chart c s s=codeP c:=by
  have he:=c.interpolate_e h.pos h.toSun.range.2.2.2
  rw [h.pole,sub_zero] at he
  have hz:Ascend.height c (Ascend.base c)=0:=h.toRest.level
  rw [chart,E,h.firstA,h.firstC,h.margin_start,←he,Shelf.code,hz]
theorem line_start:line c s s=c:=by rw [line,h.chart_start,Shelf.recover]
theorem travel (hx:x∈Ioo 0 s) (ht:C c s x∈Icc (c.C-c.θ) c.C):
    Trim (line c s x) ∧ Good (line c s x) ∧ Rest (line c s x):=by
  let p:=line c s x
  have hv:=Ioo_subset_Ioc_self hx
  obtain ⟨hs,ha,hb⟩:=output c s x (h.ghost_sun hv ht)
  have he:0<W₁ p:=h.boundW hv
  have hp:Rock.K p x=0:=ghost_peak c s x hx.1
  have hθ:0≤p.θ:=by unfold p;rw [shape];linarith only [ht.1]
  have hl:P p x<p.β:=hb.symm ▸ (lt_add_of_pos_right _ (h.surplus x))
  have hw:0<gauge p:=by
    have hu:=score_peak hs hx.1 (h.above hx) hp he
    change 0<score₀ p x at hu
    change p.α=0 at ha
    unfold gauge;rw [ha,zero_add]
    unfold score₀ W₁ at hu he
    linarith only [hu,mul_lt_mul_of_pos_left hl he]
  have hg:p.θ*(1+p.A)<p.α+p.β:=by
    apply (mul_lt_mul_iff_right₀ he).mp
    have hu:0≤p.A*p.θ*(1+p.A):=by have ha:0<p.A:=hs.pos;positivity
    unfold W₁ gauge Params.k at *
    linarith only [hw,hu]
  have hd:Trim p:=⟨⟨hs,hθ,ha.le,hg⟩,fun _=>⟨he,hw⟩⟩
  have hP {y:ℝ} (hy:0<y):P p y<p.β:=by
    have hh:=upper_bound hd.toSun hx.1 hp.ge hy
    rw [hp,mul_zero,add_zero] at hh
    exact hh.trans_lt hl
  have hus:Entry p:=⟨fun _ hy hz=>hd.toCourse.inside (by linarith only [hy]) hz hy.ne' (hP hy),
    hd.toCourse.arrive (hP hd.pos)⟩
  have hz:p.A≤1:=((h.rangeA hv).2.trans (small h.toSun h.lower).le)
  have hh:=hd.bay hus (hd.toCourse.exit (tight hd.toSun hz))
  exact ⟨hd,hh,hh.rest ha⟩
end Initial
end Stream.Lowland

end Chambers.Ascend.Dune
