import AscendDuneRillCanvas261
import AscendDuneReelProbe261
import AscendDuneReelDetect261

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

namespace Stream.Rill
open FourCycles Confinement Restoration One.Stable
open Arch.Arc.Loom
variable {p:Params} {s t:ℝ} {v:Shelf.Site}

namespace Chord
open Arch
open Arch.Reel (Design Pole)
open Arch.Knit (stem Vars Graph key)
open Boom.Splash.Pond (readP read_reg root_read)
open FourCycles.Confinement (Signed)
variable (a:Design p) (V:Signed (field (model p)) (vertex p))

def sceneP (a:Design p):Scene p (vertex p):=⟨a.mark,a.point,a.reg,a.solved⟩
def D (u:Row):=Knit.D (a.gap V) (readP u)
include a in
theorem start_read:readP (pt p 0)=Knit.origin (stem p):=root_read a.weak.rest
theorem smooth:ContDiffAt ℝ 2 (D a V) (pt p 0):=by
  have he:=a.regular V
  rw [←start_read a] at he
  exact he.comp (f:=readP) _ (by unfold readP key;fun_prop)
theorem value:D a V (pt p 0)=Ascend.score p*a.fact V (stem p):=by
  rw [D,start_read a,(a.identity V).self_of_nhds,a.pressure_eq]
theorem detect:∀ᶠu in 𝓝 (pt p 0),0<u.2→∃k:ℝ,0<k∧
    (sceneP a).gap u=k*(u.1.2.2.2+u.2^2*D a V u):=by
  have ht:Tendsto readP (𝓝 (pt p 0)) (𝓝 (Knit.origin (stem p))):=by rw [←start_read a];exact read_reg.tendsto _
  filter_upwards [ht.eventually (a.physical_norm V),
    ht.eventually ((Knit.M_smooth (a.smooth V) 1).continuousAt.eventually_mem (Ioi_mem_nhds (a.margin V)))] with u hu he hr
  exact ⟨_,mul_pos hr he,(hu hr).2⟩
theorem flat (h:Pole p) (hb:bud f p 0):Ascend.score p=0:=by
  obtain ⟨a⟩:=Reel.exists_design h
  obtain ⟨V⟩:=h.zeroTrace.sectionFlow
  obtain ⟨s⟩:=Knit.solve (a.regular V)
  have ht:Tendsto readP (𝓝 (pt p 0)) (𝓝 (Knit.origin (stem p))):=by rw [←start_read a];exact read_reg.tendsto _
  have hh:Knit.rail s.Y (stem p,0)=0:=by
    by_contra hn
    obtain ⟨u,⟨m,j⟩,⟨hy,he,hG⟩,hk,hr⟩:=((mem_closure_iff_frequently.mp hb).and_eventually
      ((continuousAt_fst.eventually (Scene.visible (sceneP a) h.toGood h.pos)).and
        ((ht.eventually (a.behaves V s)).and (ht.fst_nhds.eventually ((Knit.rail_reg s.reg).continuousAt.eventually_ne hn))))).exists
    have hm:m=a.mark u.1:=hG.toSun.upper_eq hG.pure hy he j.edge.pos j.edge.zero
    subst m
    exact hr (((hk j.edge.ray.pos).2 j.edge).mp j.flat)
  have he:s.Y (stem p,0)=0:=by simpa [Knit.rail] using hh
  rw [s.coeff.self_of_nhds,(a.identity V).self_of_nhds,a.pressure_eq,neg_eq_zero,mul_eq_zero] at he
  exact he.resolve_right (a.fact_pos V).ne'

end Chord
end Stream.Rill
end Chambers.Ascend.Dune
