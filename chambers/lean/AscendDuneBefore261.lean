import AscendDuneChannelCentral261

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

namespace MotionEnds
variable {g:ℝ→Params} {s t r:ℝ}
def Before (n:ℕ) (b:Bool) (f:Coeff) (g:ℝ→Params) (s t:ℝ):=∀r∈Ico s t,Stays n b f (g r)
theorem Before.touch (h:Before n b f g s t) (ht:s<t) (hg:ContinuousAt (fun r=>codeP (g r)) t):
    Touch n b f (codeP (g t)):=by
  apply attached_left ht hg
  simpa only [Before,Shelf.recover] using h
theorem Before.near (h:Before n b f g s t) (ht:s<t):∀ᶠu in 𝓝[<] t,Stays n b f (g u):=by
  filter_upwards [Ioo_mem_nhdsLT ht] with u hu
  exact h _ (Ioo_subset_Ico_self hu)
theorem either (h:Stays n b f (g s)) (hg:∀r∈Icc s t,ContinuousAt (fun u=>codeP (g u)) r) :
    Before n b f g s t ∨ ∃r∈Ioo s t,Before n b f g s r ∧ ¬Rig n b (g r):=by
  by_cases hv:∃r∈Ioo s t,Before n b f g s r ∧ ¬Rig n b (g r)
  · exact .inr hv
  left
  intro u hu
  have h₁:∀r∈Icc s u,Stays n b f (g r):=by
    apply Duets.forever (Q:=fun r=>Stays n b f (g r)) h
    · intro r hr hk
      have hm:Stays n b f (param (codeP (g r))):=by simpa
      filter_upwards [(hg _ ⟨hr.1,hr.2.trans hu.2.le⟩).eventually hm.near] with y hy _
      rwa [Shelf.recover] at hy
    intro r hr hh
    have hy:Rig n b (param (codeP (g r))):=by
      rw [Shelf.recover]
      by_contra hn
      exact hv ⟨r,⟨hr.1,hr.2.trans_lt hu.2⟩,hh,hn⟩
    simpa using Stays.limit hy (Before.touch hh hr.1 (hg _ ⟨hr.1.le,hr.2.trans hu.2.le⟩))
  exact h₁ _ ⟨hu.1,le_rfl⟩
end MotionEnds
end Chambers.Ascend.Dune
