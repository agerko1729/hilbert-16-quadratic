import AscendDuneBefore261
import AscendDunePrior261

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

namespace Channel
open Dune.Stream (lo hi)
open Bautin.Sky (Mismatch)
variable {t:ℝ}

open MotionEnds (Before)
variable {d:Ascend.Base} {s:ℝ} {g:ℝ→Params}

theorem no_back (h:Good (g t)) (hp:Before n b f g s t) (ht:s<t)
    (he:∀u,fit (g t).flipped (Ascend.base (g u).flipped)=(g u).flipped)
    (hd:HasDerivAt (fun u=>Ascend.base (g u).flipped) d t)
    (a:Load.Driver (g t).flipped (0,d)) :LowerHard (g t):=by
  apply lower_hard h
  intro m _ _ hm u hu hf
  obtain ⟨r,⟨⟨m',z,hh⟩,_⟩,hr⟩:=((hp.near ht).and (Load.prior h.toSun.flip hu hm hf rfl hd a)).exists
  rw [he] at hr
  obtain ⟨m,hm,hy⟩:=hr
  exact hh.toGlass.no_other hm hy
theorem steady_back (h:Good (turn c t)) (hp:Before n b f (turn c) s t) (ht:s<t):
    LowerHard (turn c t):=by
  have ha:0<c.A:=h.pos
  have he:HasDerivAt (fun u=>Ascend.base (turn c u).flipped) (0,1/c.A,0) t:=by
    exact (hasDerivAt_const t (1/c.A)).prodMk
      (((((hasDerivAt_id' t).const_sub c.e).neg.div_const c.A).congr_deriv (by ring)).prodMk
        (hasDerivAt_const t (c.j/c.A^2)))
  exact no_back h hp ht (fun _=>rfl) he (Load.light _ _ _ (by intro r hr;positivity))
structure Drag (f:Coeff) (c:Params) : Prop extends Good c where
  angle:c.θ<0
  touch:Touch 1 false f (codeP c)
  safe:¬circuit (model c)
  lower:LowerHard c
structure Hitch (f:Coeff) (c:Params) (m:Plane) (x:ℝ) : Prop extends Drag f c where
  hot:0<c.field.trace m
  edge:Cross c m x
  flat:deriv (Δ c m) x=0
theorem Drag.hitch (h:Drag f c) (ht:0<c.R c.A) (he:¬Rig 1 false c):∃m x,Hitch f c m x:=by
  by_contra! hh
  exact he (coax h.toGood h.angle ht h.safe
    (fun m _ _ hm x hx hf=>hh m x ⟨h,hm,hx,hf⟩) h.lower h.touch)
theorem line (h:Backing 1 false c m z) (ht:c.θ<0)
    (he:∀t∈Icc 0 (duration c),Stream.Entry (turn c t)):
    Drag (model c) (turn c (duration c)) ∨ ∃t∈Ioo 0 (duration c),∃m x,Hitch (model c) (turn c t) m x:=by
  have hs:Stays 1 false (model c) (turn c 0):=by
    rw [initial];exact ⟨⟨_,_,h⟩,Access.from_join (.refl h.live)⟩
  have hr:=duration_pos h
  have hd {t:ℝ} (hu:t∈Ioc 0 (duration c)) (hp:Before 1 false (model c) (turn c) 0 t):
      Drag (model c) (turn c t):=by
    obtain ⟨hg,hv⟩:=advance h ht (Ioc_subset_Icc_self hu) (he _ (Ioc_subset_Icc_self hu))
    exact ⟨hg,ht,hp.touch hu.1 (steady c).continuousAt,hv,steady_back hg hp hu.1⟩
  rcases MotionEnds.either (t:=duration c) hs (fun _ _=>(steady c).continuousAt) with hp|⟨r,hr,hp,hv⟩
  · exact .inl (hd ⟨hr,le_rfl⟩ hp)
  exact .inr ⟨r,hr,(hd (Ioo_subset_Ioc_self hr) hp).hitch (active h.toSun hr.2) hv⟩
end Channel
end Chambers.Ascend.Dune
