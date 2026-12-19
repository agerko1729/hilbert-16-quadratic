import AscendDuneGladeClose261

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


namespace Glade
open FourCycles Confinement Restoration One.Stable
open Duets (Cold)
open Gulf (Rail Desk)
variable {p:Params} {a b t s:ℝ}
local notation "idx" => FourCycles.One.index
open Stream.Rill (total)
variable {i:Angle} {w:Plane} {M:ℝ}

def Supported (f:Coeff) (i:Angle):=∃c m x,Pin f c m x∧angles c=i
structure Pathway (g:ℝ→Angle) (a b:ℝ):Prop where
  order:a≤b
  angle:∀t∈Icc a b,ContinuousAt g t∧Sun (axis (g t))∧(axis (g t)).θ<0
  slide:∀t∈Icc a b,Focused.strength (axis (g t))<5 →
    ∃s>(g t).2,∀u∈Ioo (g t).2 s,∃z∈Ioc t b,g z=((g t).1,u)
theorem Pathway.through {g:ℝ→Angle} (h:Pathway g a b) (hf:Supported f (g a)):Height f∨Supported f (g b):=by
  obtain ⟨p,m,x,hP,hA⟩:=hf
  obtain ⟨s,hs,hB⟩:=chooses hP.toSun hP.toEdge.rail.choose_spec.below
  have hc:ContinuousOn (fun t=>highGap (axis (g t))) (Icc a b):=by
    intro t ht; exact ((high_reg (h.angle _ ht).2.1).comp (h.angle _ ht).1).continuousWithinAt
  obtain ⟨R,hR⟩:=(isCompact_Icc.image_of_continuousOn hc).bddAbove
  let M:=max R (Gap p)+1
  let S:Set ℝ:={t∈Icc a b|Found f s M (g t)}
  have h₀:a∈S:=⟨⟨le_rfl,h.order⟩,p,m,x,hP,hA,hB,(le_max_right _ _).trans_lt (lt_add_one _)⟩
  have hd:closure S⊆Icc a b:=closure_minimal (fun _ h=>h.1) isClosed_Icc
  obtain ⟨t,hT,hM⟩:=(isCompact_Icc.of_isClosed_subset isClosed_closure hd).exists_isMaxOn
    ⟨a,subset_closure h₀⟩ continuous_id.continuousOn
  have ht:=hd hT
  obtain ⟨hv,hS,hθ⟩:=h.angle _ ht
  have ha:highGap (axis (g t))<M:=
    ((hR (mem_image_of_mem _ ht)).trans (le_max_left _ _)).trans_lt (lt_add_one _)
  have hh:∃ᶠu in 𝓝 (g t),Found f s M u:=
    hv.frequently ((mem_closure_iff_frequently.mp hT).mono fun _ h=>h.2)
  have hn:∀u∈Ioc t b,¬Found f s M (g u):=fun _ hu he=>hu.1.not_ge
    (hM (subset_closure (show _∈S from ⟨⟨ht.1.trans hu.1.le,hu.2⟩,he⟩)))
  rcases endgame hS hθ hs ha hh with he|he|he
  · exact .inl he
  · rcases ht.2.lt_or_eq with hr|rfl
    · obtain ⟨u,hu,hg⟩:=((show ∀ᶠu in 𝓝[>] t,u∈Ioc t b from Ioc_mem_nhdsGT hr).and
        ((hv.eventually he.near).filter_mono nhdsWithin_le_nhds)).exists
      exact (hn u hu hg).elim
    obtain ⟨c,m,x,hc,hh,_⟩:=he
    exact .inr ⟨c,m,x,hc,hh⟩
  obtain ⟨y,hY,hg⟩:=h.slide t ht he.1
  obtain ⟨u,hu,hx⟩:=he.2 y hY
  obtain ⟨v,hv,he⟩:=hg u hu
  exact (hn _ hv (he.symm ▸ hx)).elim

end Glade

end Chambers.Ascend.Dune
