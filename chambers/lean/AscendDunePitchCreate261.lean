import AscendDunePitchTail261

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

namespace Port
variable (h:Port p V σ)
include h
local notation "A₀" => stop p σ
local notation "φ" => I p V σ (pole p)
local notation "χ" => I p V σ (ramp p σ)

theorem create (hl:0<L) (hu:L≤A₀) (hr:p.A<R) (he:φ L<φ R):Nonempty (Cord p V σ):=by
  have hLR: L<R := (hu.trans_lt h.wide.2).trans hr
  let e:=fun t=>pressure p σ t/W p V t
  have hd:∀t,0<t→t∈Outside L R→HasDerivAt φ (e t) t:=by
    intro t ht hh
    rcases h.tail hu hr hh with hm|hm
    · exact h.pole_D ht (hm.trans_lt h.wide.2).ne
    exact h.pole_D ht hm.ne'
  obtain ⟨f,d,hf,hg,hi,hj,hK⟩:=interpolate hLR he (a:=e L) (b:=e R)
    (div_pos (h.strict hl (.inl hu)) (h.Wp L)) (div_pos (h.strict (hl.trans hLR) (.inr hr)) (h.Wp R))
  let g:=splice L R f φ
  let u:=M p V σ g
  let q:=fun t=>W p V t*splice L R d e t
  have hQ {t:ℝ} (ht:0<t):HasDerivAt u (B p V t*u t+t*(1+t)/V t-σ+q t) t:=
    h.MD ht (splice_D (fun t ht=>(hK t ht).1) hd hf hg hi hj ht)
  have hA {t:ℝ} (ht:t∈Icc L R):q t=W p V t*d t:=by simp only [q,splice,ite_eq_left ht]
  have hB {t:ℝ} (ht:t∉Icc L R):q t=pressure p σ t ∧ u t=pole p t:=by
    constructor
    · simp only [q,splice,ite_eq_right ht,e]
      exact mul_div_cancel₀ _ (h.Wp _).ne'
    apply sub_eq_zero.mp
    rw [show u t=M p V σ g t from rfl,h.sub]
    simp only [g,splice,ite_eq_right ht,sub_self,mul_zero]
  have hC:ContinuousOn q (Icc L R):=by
    intro t ht
    have hW:ContinuousAt (fun t=>W p V t*d t) t :=
      (h.WD (hl.trans_le ht.1)).continuousAt.fun_mul (hK _ ht).2.1
    exact hW.continuousWithinAt.congr (fun _ ht=>hA ht) (hA ht)
  refine ⟨⟨u,q,fun _=>hQ,?_,?_⟩⟩
  · obtain ⟨z,hz,hZ⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hLR.le) hC
    have hU:0<q z:=(hA hz).trans_gt (mul_pos (h.Wp _) (hK _ hz).2.2)
    have hV:0<σ/(1+2*p.q):=div_pos h.aim (by linarith only [h.side.left])
    refine ⟨min (q z) _,lt_min hU hV,fun t hp=>?_⟩
    by_cases ht:t∈Icc L R
    · exact (min_le_left _ _).trans (hZ ht)
    rw [(hB ht).1]
    exact (min_le_right _ _).trans (h.pressure_bound hp (h.tail hu hr (fun hv=>ht (Ioo_subset_Icc_self hv))))
  let F:=fun y=>|u y/y|+|q y|
  have hF:ContinuousOn F (Icc L R):=by
    intro t ht
    have hy:=hl.trans_le ht.1
    have hU:ContinuousAt (fun t=>u t/t) t:=by
      have ha:=(hQ hy).continuousAt
      fun_prop (disch:=positivity)
    exact hU.abs.continuousWithinAt.add (hC t ht).abs
  obtain ⟨K,hK⟩:=(isCompact_Icc.image_of_continuousOn hF).bddAbove
  obtain ⟨J,hJ⟩:=h.tail_bound hl hu hr
  refine ⟨max K J,fun t hp=>?_⟩
  by_cases ht:t∈Icc L R
  · exact (hK (mem_image_of_mem F ht)).trans (le_max_left ..)
  rw [(hB ht).1,(hB ht).2]
  exact (hJ _ (fun hv=>ht (Ioo_subset_Icc_self hv)) hp).trans (le_max_right ..)
end Port
end Pitch
end Arc
end Arch

end Chambers.Ascend.Dune
