import ZephyrBrookLight261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {q0 : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} 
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

open Bautin.Sky (Tent res off g)
local notation "δ₀" => Bautin.Sky.dip
namespace Zephyr
variable {p d:Params} {s w:ℝ}

namespace Brook
open Stream.Rill
variable {t:ℝ}
open Arch.Arc.Loom (Scene)
open Arch.Arc.Loom.Boom (Floor)
theorem level (h:Air p) (hv:0<Ascend.score p) (ht:Touch 1 true f (codeP p)):Floor p (vertex p):=by
  intro y hy hs
  by_contra! hn
  obtain ⟨a⟩:=air_scene h
  obtain ⟨x,hx,hh⟩:=inner h hv hy
  have hr:=h.toGood.rest h.level
  have hu:(param (codeP p)).field.eval (a.mark (codeP p))=0:=by simpa [a.point] using hr.zero
  have hg:0<(a.mark (codeP p)).2:=by rw [a.point];exact h.pos
  have hS:Duets.Span (param (codeP p)) (a.mark (codeP p)) x y:=by simpa [a.point] using hs.part hx.1
  have hP:=Shelf.fixed_ray h.left a.smooth (hS _ ⟨le_rfl,hx.2.le⟩) hu
  have hN:=Shelf.fixed_ray h.left a.smooth (hS _ ⟨hx.2.le,le_rfl⟩) hu
  have hJ:∀ᶠw in 𝓝 (codeP p),0<Δ (param w) (a.mark w) x∧Δ (param w) (a.mark w) y<0:=by
    have hh':0<Δ (param (codeP p)) (a.mark (codeP p)) x:=by simpa [a.point] using hh
    have hn':Δ (param (codeP p)) (a.mark (codeP p)) y<0:=by simpa [a.point] using hn
    exact (hP.eventually_mem (Ioi_mem_nhds hh')).and (hN.eventually_mem (Iio_mem_nhds hn'))
  obtain ⟨v,⟨m,z,k⟩,hsol,hup,hband,hs,hn⟩:=(ht.rig.and_eventually (a.solved.and
    ((a.smooth.continuousAt.snd.eventually_mem (Ioi_mem_nhds hg)).and ((Shelf.fixed_band h.left a.smooth hS hu).and hJ)))).exists
  have he:=k.toSun.upper_eq k.pure k.up k.zero hup hsol
  rw [he] at hband hs hn
  exact hn.not_ge (shallow k hband hx.2 hs).le
theorem neutral (h:Air p) (hv:0<Ascend.score p) (ht:Touch 1 true f (codeP p)) (hx:Cross p (vertex p) x):
    deriv (Δ p (vertex p)) x=0:=by
  have hf:=level h hv ht
  obtain ⟨R,hr,hs,_⟩:=outer hx hf (.inr ⟨(h.toGood.rest h.level).weak,pos_first (h.toGood.rest h.level) hv⟩)
  apply IsLocalMin.deriv_eq_zero
  filter_upwards [Ioo_mem_nhds hx.ray.pos hr] with y hy
  rw [show Δ p (vertex p) x=0 from sub_eq_zero.mpr hx.fix]
  exact hf _ hy.1 (fun z hz=>hs _ ⟨hz.1,hz.2.trans hy.2.le⟩)

end Brook

end Zephyr
end Chambers.Ascend.Dune
