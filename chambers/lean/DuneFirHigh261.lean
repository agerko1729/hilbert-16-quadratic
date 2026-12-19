import AscendDuneGladeBlaze261
import AscendDuneGladePress261
import AscendDuneTwigTie261
import AscendDuneArchQuiet261
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.Dune.Glade.Fir
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open Bautin (model)
open Bautin.Sky (Flight Roof Mismatch)
local notation "ChartZ" => Shelf.Site
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
local notation "Δ" => Duets.D
local notation "idx" => FourCycles.One.index
variable {p c:Params} {f:Coeff} {m z:Plane} {x y t L s a b:ℝ} {v:ChartZ}
open Arch (chart point port)
open Arch.Twig.Tie (Eligible)

structure High (p:Params):Prop extends Summit p where
  large:5<Focused.strength p
namespace High
variable (h:High p)
include h
theorem rest:Rest p:=h.toGood.rest h.pole
theorem tail:p.k<p.q*p.A:=gate h.rest h.angle h.fair
theorem calm (hF:¬Nonempty (Flight p.flipped)):¬circuit (model p):=
    fun e=>(h.toSun.emits h.pure e).elim h.toSummit.inactive hF
theorem top (hu:Touch 2 true f (codeP p)):Top p:=by
  have ha:=Channel.weak_back h.toGood h.angle.le h.pole
  simpa only [Shelf.recover] using Channel.shelter (by simpa using h.toGood) (by simpa using ha) hu

open FourCycles FourCycles.One.Stable FourCycles.Confinement FourCycles.Restoration
theorem clean (hc:¬circuit (model p)) (ht:Top p):Chambers.Hopf.Clean (model p) (vertex p):=by
  have hr:=h.rest
  have he:=h.toGood.simple h.pole hc (fun _ hx=>(h.toSummit.empty _ hx).elim) ht.lower
  refine ⟨he.zero,he.positive,he.trace,he.simple,he.infinite,he.nocircuit,?_,he.only⟩
  intro z T hT
  have hg:=hT.projects
  rw [model_field] at hg
  obtain ⟨m,hm,hs⟩:=Basin.encloses hg
  have hy:=ht hg
  have hp:0<m.2:=by
    obtain ⟨r,_,_,hv⟩:=launches hg hs
    have :=hy (hv true)
    simpa [upperHalfPlane,launch] using this
  rw [h.toSun.upper_eq h.pure (m:=vertex p) hr.pos hr.zero hp hm] at hs
  obtain ⟨u,_,hu,he⟩:=launches hg hs
  exact h.toSummit.empty _ ⟨hr.zero,hr.pos,disk_return hg hs hr.zero (horiz p) hu (he true) _ ⟨hu,le_rfl⟩,
    periodic_fixed hg hs hr.zero (horiz p) hu (he true)⟩
theorem field (hc:¬circuit (model p)) (hu:Touch 2 true f (codeP p)):Arch.Twig.Field p true:=
  ⟨⟨h.toGood,h.pole,h.large.ne'⟩,h.fair,mul_pos_of_neg_of_neg (sub_neg.mpr h.large) (by norm_num [sign]),h.clean hc (h.top hu)⟩
end High
def Reach (f:Coeff) (p:Params):=Touch 2 true f (codeP p) ∧ ¬circuit (model p)
abbrev Aim (f:Coeff):=Arch.Twig.Tie.Home true f
end Chambers.Ascend.Dune.Glade.Fir