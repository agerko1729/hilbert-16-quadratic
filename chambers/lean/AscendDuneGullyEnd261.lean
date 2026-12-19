import AscendDuneGullyCorrect261
import AscendDuneGullyDepth261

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

theorem reached (h:Initial c s) (ht:0<c.θ) (hl:Land f c):Goal f:=by
  obtain ⟨t,ht',hc⟩:=h.time ht
  have hb:=sub_pos.mpr ht'.2
  let g:=fun u=>line c s (s-u)
  have hI (u) (hu:u∈Icc 0 (s-t)):s-u∈Icc t s:=⟨by linarith only [hu.2],sub_le_self _ hu.1⟩
  have hX (u) (hu:u∈Ioc 0 (s-t)):s-u∈Ioo 0 s:=⟨ht'.1.trans_le (hI _ (Ioc_subset_Icc_self hu)).1,sub_lt_self _ hu.1⟩
  have hC (u) (hu:u∈Icc 0 (s-t)):=h.rangeC ht ht' hc (hI _ hu)
  have hθ (u) (hu:u∈Ico 0 (s-t)):0<(g u).θ:=by
    rw [show (g u).θ=C c s (s-u)-c.C+c.θ from shape ..]
    linarith only [(hC u (Ico_subset_Icc_self hu)).2 (by linarith only [hu.2])]
  have h₀:g 0=c:=by unfold g;rw [sub_zero,h.line_start]
  have hu:Land f (g 0):=h₀.symm ▸ hl
  have hr:Land f (g (s-t)):=by
    apply hu.path hb _ _ hθ
    · rintro u hu hs ⟨v⟩
      have hw:=(hC u (Ioc_subset_Icc_self hu)).1
      obtain ⟨ha⟩:=h.corrected (hX u hu) hw
      apply breach (g:=line c s) (x:=s-u) (f:=f) v (h.travel (hX u hu) hw).2.2 ha (fun _=>rfl)
      filter_upwards [Ioo_mem_nhdsGT (sub_lt_self s hu.1)] with x hx
      have h₁:s-x∈Ioo 0 u:=⟨sub_pos.mpr hx.2,by linarith only [hx.1]⟩
      have h₂:s-x∈Ioo 0 (s-t):=⟨h₁.1,h₁.2.trans_le hu.2⟩
      have hh:Land f (g (s-x)):=hs _ (Ioo_subset_Ico_self h₁)
      have hv:=hθ _ (Ioo_subset_Ico_self h₂)
      have ha:=(h.travel (hX _ (Ioo_subset_Ioc_self h₂)) (hC _ (Ioo_subset_Icc_self h₂)).1).2.2.pole
      simp only [g,sub_sub_cancel] at hh hv ha
      exact ⟨hh,hv,ha⟩
    · intro u hu
      have he:=hI _ hu
      exact (h.reg ⟨ht'.1.trans_le he.1,he.2⟩).comp (f:=fun x=>s-x) (by fun_prop)
    intro u hu
    rcases hu.1.eq_or_lt with rfl|hh
    · rw [h₀];exact ⟨hl.toTrim,hl.good⟩
    obtain ⟨h,hg,_⟩:=h.travel (hX _ ⟨hh,hu.2⟩) (hC _ hu).1
    exact ⟨h,hg⟩
  apply hr.cross
  simp only [g,sub_sub_cancel,shape,hc];ring
end Stream.Lowland

namespace Stream
theorem bridge (h:Rig 1 false c) (ht:0<c.θ) : ∃d,Stays 1 false (model c) d ∧ d.θ<0 :=by
  rcases (shore h ht).reduction with hd|⟨c',h',he,hθ⟩
  · exact hd
  rcases Lowland.weak h' hθ he with hd|⟨c',s,h',ht,hh⟩
  · exact hd
  exact Lowland.reached hh ht h'
end Stream

end Chambers.Ascend.Dune
