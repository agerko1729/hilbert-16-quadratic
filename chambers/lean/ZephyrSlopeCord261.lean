import ZephyrSlopePressure261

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
namespace Zephyr.Slope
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
variable {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
open Arch.Arc
open Motion (col Q)
open Joint (loc)
open Dune.Course (integral)
variable {L R:ℝ} {σ:Plane} {V:ℝ→ℝ}

namespace Port
variable (h:Port p V σ)
include h
local notation "A₀" => stop p σ
local notation "φ" => I p V σ (pole p)

omit h in
def Outside (L R:ℝ):= (Ioo L R)ᶜ
theorem tail {y:ℝ} (hu:L≤A₀) (hr:p.A<R) (ht:y∈Outside L R):y≤A₀∨p.A<y:=by
  by_cases hy:y≤L
  · exact .inl (hy.trans hu)
  exact .inr (hr.trans_le (le_of_not_gt (fun hR=>ht ⟨lt_of_not_ge hy,hR⟩)))
theorem tail_bound (hl:0<L) (hu:L≤A₀) (hr:p.A<R):
    ∃B,∀y∈Outside L R,0<y→|pole p y/y|+|pressure p σ y-σ.2*y|≤B:=by
  have hv:=hu.trans_lt h.wide.2
  let t:=min (p.A-L) (R-p.A)
  have ht:0<t:=lt_min (sub_pos.mpr hv) (sub_pos.mpr hr)
  let b:=1+|p.A|/t
  refine ⟨b+(|σ.1|+(1+2*p.q)+|2*p.q-1| *b+b^2),fun y hy hp=>?_⟩
  have hB:t≤|p.A-y|:=by
    rcases le_or_gt y L with ha|ha
    · exact (min_le_left _ _).trans ((sub_le_sub_left ha _).trans (le_abs_self _))
    have hu:R≤y:=le_of_not_gt (fun hu=>hy ⟨ha,hu⟩)
    rw [abs_sub_comm];exact (min_le_right _ _).trans ((sub_le_sub_right hu _).trans (le_abs_self _))
  have hN:p.A-y≠0:=abs_pos.mp (ht.trans_le hB)
  let x:=y/(p.A-y)
  have hh:|x|≤b:=by
    rw [show x=p.A/(p.A-y)-1 by unfold x;field_simp;ring]
    have he:=abs_sub (p.A/(p.A-y)) 1
    rw [abs_div,abs_one] at he
    exact he.trans (by unfold b;linarith only [div_le_div_of_nonneg_left (abs_nonneg p.A) ht hB])
  have ha:|pole p y/y|≤b:=by
    rw [show pole p y/y=x by unfold pole x;field_simp];exact hh
  apply add_le_add ha
  rw [show pressure p σ y-σ.2*y=σ.1+δ p y-(2*p.q-1)*x+x^2 by unfold pressure x;rw [h.flat];ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_) ?_)
  · rw [abs_mul]
    apply add_le_add _ (mul_le_mul_of_nonneg_left hh (abs_nonneg _))
    exact (abs_add_le _ _).trans (add_le_add_right ((abs_of_pos (δ_pos h.side hp)).trans_le (δ_le h.side hp)) _)
  rw [abs_pow];gcongr
end Port

structure Cord (p:Params) (V:ℝ→ℝ) (σ:Plane) where
  U:ℝ→ℝ
  rate:ℝ→ℝ
  derivative:∀y,0<y→HasDerivAt U (B p V y*U y+y*(1+y)/V y-(σ.1+δ p y)+rate y) y
  lower:∃a>0,∀y,0<y→a≤rate y
  upper:∃b,∀y,0<y→|U y/y|+|rate y-σ.2*y|≤b


open Pitch (interpolate splice splice_D)
namespace Port
variable (h:Port p V σ)
include h
local notation "A₀" => stop p σ
local notation "φ" => I p V σ (pole p)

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
  have hQ {t:ℝ} (ht:0<t):HasDerivAt u (B p V t*u t+t*(1+t)/V t-(σ.1+δ p t)+q t) t:=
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
    have hV:=h.aim
    refine ⟨min (q z) _,lt_min hU hV,fun t hp=>?_⟩
    by_cases ht:t∈Icc L R
    · exact (min_le_left _ _).trans (hZ ht)
    rw [(hB ht).1]
    exact (min_le_right _ _).trans (h.pressure_bound hp (h.tail hu hr (fun e=>ht (Ioo_subset_Icc_self e))))
  let F:=fun y=>|u y/y|+|q y-σ.2*y|
  have hF:ContinuousOn F (Icc L R):=by
    intro t ht
    have hy:=hl.trans_le ht.1
    have hU:ContinuousAt (fun t=>u t/t) t:=by
      have ha:=(hQ hy).continuousAt
      fun_prop (disch:=positivity)
    exact hU.abs.continuousWithinAt.add ((hC t ht).sub (continuousWithinAt_const.mul continuousWithinAt_id)).abs
  obtain ⟨K,hK⟩:=(isCompact_Icc.image_of_continuousOn hF).bddAbove
  obtain ⟨J,hJ⟩:=h.tail_bound hl hu hr
  refine ⟨max K J,fun t hp=>?_⟩
  by_cases ht:t∈Icc L R
  · exact (hK (mem_image_of_mem F ht)).trans (le_max_left ..)
  rw [(hB ht).1,(hB ht).2]
  exact (hJ _ (fun hv=>ht (Ioo_subset_Icc_self hv)) hp).trans (le_max_right ..)
end Port


end Zephyr.Slope
end Chambers.Ascend.Dune
