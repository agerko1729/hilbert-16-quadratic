import AscendDunePitchCurve261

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
namespace Arch
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Params)
open Channel (Drag Hitch)
open Bautin.Sky (Mismatch)
variable {v:Shelf.Site}

open FourCycles.One (largeRadius index)
variable {a b:ℝ}

open Dune.Course (Lift Track pace power coeff transport)
variable {g:ℝ→Params} {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}

namespace Arc
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
variable {b:Positive.Profile} {E:ℝ}

open FourCycles.Variation (κ)
open Motion (col Q)
open Joint (loc)

namespace Pitch
open Dune.Course (integral)
variable {L R σ:ℝ} {V:ℝ→ℝ}

def splice (L R:ℝ) (f g:ℝ→ℝ) (x:ℝ):=if x∈Icc L R then f x else g x
theorem splice_D {f d g e:ℝ→ℝ} (hf:∀t∈Icc L R,HasDerivAt f (d t) t)
    (hg:∀t,0<t→t∉Ioo L R→HasDerivAt g (e t) t) (hl:f L=g L) (hr:f R=g R)
    (hL:d L=e L) (hR:d R=e R) (hx:0<x):
    HasDerivAt (splice L R f g) (splice L R d e x) x:=by
  let U:=Icc L R
  let V:=(Ioo L R)ᶜ
  have hs:U∪V=univ:=by
    apply eq_univ_of_forall
    intro t
    exact (em (t∈Ioo L R)).imp (fun ht=>Ioo_subset_Icc_self ht) id
  have he {t:ℝ} (hu:t∈U) (hv:t∈V):t=L ∨ t=R:=by
    rcases hu.1.eq_or_lt with he|he
    · exact .inl he.symm
    exact .inr (le_antisymm hu.2 (le_of_not_gt fun h=>hv ⟨he,h⟩))
  have hA(f g:ℝ→ℝ):EqOn (splice L R f g) f U:=fun t ht=>if_pos ht
  have hB(f g:ℝ→ℝ)(hl:f L=g L)(hr:f R=g R):EqOn (splice L R f g) g V:=by
    intro t ht
    by_cases hu:t∈U
    · rw [hA f g hu]
      rcases he hu ht with rfl|rfl
      · exact hl
      exact hr
    exact if_neg hu
  by_cases hu:x∈U
  swap
  · have hv:x∈V:=fun hv=>hu (Ioo_subset_Icc_self hv)
    rw [hB _ _ hL hR hv]
    apply (hg _ hx hv).congr_of_eventuallyEq
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hu] with t ht
    exact if_neg ht
  by_cases hv:x∈V
  swap
  · rw [hA _ _ hu]
    apply (hf _ hu).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds (not_not.mp hv)] with t ht
    exact hA _ _ (Ioo_subset_Icc_self ht)
  have h₁:HasDerivWithinAt (splice L R f g) (splice L R d e x) U x:=by
    rw [hA _ _ hu]
    exact (hf _ hu).hasDerivWithinAt.congr (hA f g) (hA f g hu)
  have h₂:HasDerivWithinAt (splice L R f g) (splice L R d e x) V x:=by
    rw [hB _ _ hL hR hv]
    exact (hg _ hx hv).hasDerivWithinAt.congr (hB f g hl hr) (hB f g hl hr hv)
  exact (h₁.union h₂).hasDerivAt (hs ▸ univ_mem)
end Pitch
end Arc
end Arch

end Chambers.Ascend.Dune
