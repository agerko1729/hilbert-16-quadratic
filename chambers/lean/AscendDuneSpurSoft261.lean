import AscendDuneSpurSole261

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

namespace Loom
open Knit (Key put key)
variable {u w:Shelf.Site} {D:Shelf.Site→ℝ}

namespace Spur
open scoped ContDiff
local notation "bp"=>Ascend.base
variable {a:Scene p m}
local notation "atp"=>Joint.loc

namespace Close
open Motion (Fix)
variable {y L R :ℝ} {D G:ℝ→ℝ}

theorem negative (h:∀r∈Icc L R,AnalyticAt ℝ D r) (hL:0<D L) (hR:D R<0)
    (hx:x∈Ioo L R) (he:D x=0) (hd:deriv D x=0) (hv:iteratedDeriv 2 D x<0)
    (hf:¬FourCountingMultiplicity D L R):∃a,Soft D L R a:=by
  have hc:ContinuousOn D (Icc L R):=fun _ h' => (h _ h').continuousAt.continuousWithinAt
  have hw:=lower₂ (h _ (Ioo_subset_Icc_self hx)) he hd hv
  obtain ⟨y,hy,hh⟩:=((show ∀ᶠt in 𝓝[<] x,t∈Ioo L x from Ioo_mem_nhdsLT hx.1).and hw).exists
  obtain ⟨a,ha,hZ,hD⟩:=find_cross false hy.1 (fun _ ht=>h _ ⟨ht.1,ht.2.trans (hy.2.trans hx.2).le⟩) ⟨hL.le,hh.le⟩
  have hA:L<a:=ha.1.lt_of_ne fun e=>hL.ne' (e.symm ▸ hZ)
  have hB:a<x:=ha.2.trans_lt hy.2
  have ha:ZeroAt D L R a:=⟨⟨hA,hB.trans hx.2⟩,hZ⟩
  have hX:ZeroAt D L R x:=⟨hx,he⟩
  refine ⟨a,ha.1,hZ,hD,?_,?_⟩
  · intro r hr
    by_contra! hs
    obtain ⟨v,hv,hv'⟩:=crosses (hc.mono (Icc_subset_Icc le_rfl (hr.2.trans ha.1.2.le))) hr.1 (.inr ⟨hs,hL⟩)
    have hu:=hv.2.trans_le hr.2
    exact hf (.inr (.inl ⟨v,a,x,hu,hB,⟨⟨hv.1,hu.trans ha.1.2⟩,hv'⟩,ha,hX,.inr (.inr hd)⟩))
  intro r hr
  by_contra! hs
  rcases le_or_gt x r with hh|hh
  · obtain ⟨v,hv,hv'⟩:=crosses (hc.mono (Icc_subset_Icc (hA.le.trans hr.1) le_rfl)) hr.2 (.inr ⟨hR,hs⟩)
    have hu:=hh.trans_lt hv.1
    exact hf (.inr (.inl ⟨a,x,v,hB,hu,ha,hX,⟨⟨hx.1.trans hu,hv.2⟩,hv'⟩,.inr (.inl hd)⟩))
  obtain ⟨y,hy,hY⟩:=((show ∀ᶠt in 𝓝[<] x,t∈Ioo r x from Ioo_mem_nhdsLT hh).and hw).exists
  obtain ⟨v,hv,hv'⟩:=crosses (hc.mono (Icc_subset_Icc (hA.le.trans hr.1) (hy.2.trans hx.2).le)) hy.1.le (.inr ⟨hY,hs⟩)
  have hu:=hr.1.trans_lt hv.1
  exact hf (.inr (.inl ⟨a,v,x,hu,hv.2.trans hy.2,ha,⟨⟨hA.trans hu,hv.2.trans (hy.2.trans hx.2)⟩,hv'⟩,hX,.inr (.inr hd)⟩))

theorem falling_grip (h:Soft D L R x) (hh:G x=0) (ha:∀t∈Icc L R,DifferentiableAt ℝ D t)
    (hb:∀t∈Icc L R,DifferentiableAt ℝ G t) (hd:∀r∈Icc L R,deriv G r<deriv D r):
    ∀t∈Ioo L R,G t=0→deriv G t<0:=by
  have he:StrictMonoOn (D-G) (Icc L R):=strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun _ h=>((ha _ h).sub (hb _ h)).continuousAt.continuousWithinAt)
    (by
      intro t ht
      have he:=interior_subset ht
      rw [deriv_sub (ha _ he) (hb _ he)];exact sub_pos.mpr (hd _ he))
  intro t ht hZ
  rcases lt_trichotomy t x with hW|rfl|hW
  · have hT:=he (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self h.mid) hW
    simp only [Pi.sub_apply,hZ,hh,h.hit,sub_zero] at hT
    exact (hT.not_ge (h.l _ ⟨ht.1.le,hW.le⟩)).elim
  · exact (hd _ (Ioo_subset_Icc_self ht)).trans_le h.descent
  have hT:=he (Ioo_subset_Icc_self h.mid) (Ioo_subset_Icc_self ht) hW
  simp only [Pi.sub_apply,hZ,hh,h.hit,sub_zero] at hT
  exact (hT.not_ge (h.r _ ⟨hW.le,ht.2.le⟩)).elim

end Close

end Spur
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
