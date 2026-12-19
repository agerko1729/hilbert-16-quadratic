import AscendDuneRillHigh261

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

theorem Seed.descending (h:Seed p) (hg:Good p) (hr:s∈Icc (center p) p.A):Good (point p s):=by
  have hc:=hr.1.trans hr.2
  have hud {y} (hy:y∈Icc (-p.A) (-s)):Reed p (-y):=by
    apply h.inside
    rw [span,uIcc_of_ge hc]
    exact ⟨by linarith only [hr.1,hy.2],by linarith only [hy.1]⟩
  have h₀:Good (point p (-(-p.A))):=by rw [neg_neg,point,h.starts hg,Shelf.recover];exact hg
  have h₁:Good (point p (-(-s))):=by
    apply Duets.forever (Q:=fun y=>Good (point p (-y))) h₀ _ _ (-s) ⟨neg_le_neg hr.2,le_rfl⟩
    · intro y hy he
      have hs:ContinuousAt (fun x:ℝ=>site p (-x)) y:=(steady (hud hy)).comp (f:=Neg.neg) (by fun_prop)
      have hn:Good (param (site p (-y))):=he
      exact (hs.eventually hn.near).mono fun _ h _=>h
    intro y hy hpre
    apply pass h.toSun h.angle (hud (Ioc_subset_Icc_self hy)) (by linarith only [hr.1,hy.2])
    filter_upwards [Ioo_mem_nhdsGT (show -y<p.A by linarith only [hy.1])] with t ht
    simpa only [neg_neg] using hpre (-t) ⟨neg_le_neg ht.2.le,by linarith only [ht.1]⟩
  rwa [neg_neg] at h₁

def outlet (p:Params):Shelf.Site:=site p (center p)
theorem Seed.outlet (h:Seed p) (hg:Good p) (ht:Touch 2 false f (codeP p)):
    Touch 2 false f (outlet p):=by
  let S:=site p '' span p
  have he:ContinuousOn (site p) (span p):=fun s hs=>(steady (h.inside hs)).continuousWithinAt
  have hS:IsPreconnected S:=isPreconnected_uIcc.image _ he
  refine Arch.Twig.Field.path hS ?_ ⟨_,left_mem_uIcc,h.starts hg⟩ ⟨_,right_mem_uIcc,rfl⟩ ht
  rintro _ ⟨s,hs,rfl⟩
  have hu:=h.inside hs
  apply (seed h.toSun h.angle hu).valid
  rw [span,uIcc_eq_union] at hs
  exact hs.elim (fun h'=>h.ascending hg hu h'.1 h'.2) (h.descending hg)

end Stream.Rill
end Chambers.Ascend.Dune
