import AscendDunePitchCurrent261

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

open Joint (Maps)
open FourCycles.Variation (restored dilated dilated_rate_general)
variable {J:Maps} {D:Point→ℝ} {β:Point} {U:ℝ→ℝ} {u:Flight p}

theorem persisted {a b:ℝ→ℝ} {T:ℝ} (ht:0<T) (ha:∀t∈Icc 0 T,ContinuousAt a t)
    (hb:∀t∈Icc 0 T,HasDerivAt b (a t*b t) t) (hg:∃t∈Icc 0 T,0<b t):
    ∀t∈Icc 0 T,0<b t:=by
  let c:=fun t=>min T (max 0 t)
  have hc:Continuous c:=by unfold c;fun_prop
  have hr(t:ℝ):c t∈Icc 0 T:=⟨le_min ht.le (le_max_left _ _),min_le_left _ _⟩
  have he(t:ℝ)(h:t∈Icc 0 T):c t=t:=by unfold c;rw [max_eq_right h.1,min_eq_right h.2]
  have hh:Continuous (a ∘ c):=continuous_iff_continuousAt.mpr (fun t=>(ha _ (hr t)).comp hc.continuousAt)
  let W:=fun t=>Real.exp (-integral 0 (a ∘ c) t)
  have hD(t:ℝ)(h:t∈Icc 0 T):HasDerivAt (fun t=>W t*b t) 0 t:=by
    have hg:HasDerivAt (integral 0 (a ∘ c)) (a t) t:=by
      have hA:HasDerivAt (integral 0 (a ∘ c)) ((a ∘ c) t) t:=
        intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable _ _) hh.stronglyMeasurable.stronglyMeasurableAtFilter hh.continuousAt
      simpa [he _ h] using hA
    apply (hg.fun_neg.exp.fun_mul (hb _ h)).congr_deriv
    ring
  have hu:MonotoneOn (fun t=>W t*b t) (Icc 0 T):=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t h=>(hD _ h).continuousAt.continuousWithinAt)
      (fun t h=>(hD _ (interior_subset h)).differentiableAt.differentiableWithinAt)
      (fun t h=>(hD _ (interior_subset h)).deriv.ge)
  have hd:AntitoneOn (fun t=>W t*b t) (Icc 0 T):=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun t h=>(hD _ h).continuousAt.continuousWithinAt)
      (fun t h=>(hD _ (interior_subset h)).differentiableAt.differentiableWithinAt)
      (fun t h=>(hD _ (interior_subset h)).deriv.le)
  obtain ⟨s,hs,hp⟩:=hg
  intro t ht
  have hh:W s*b s≤W t*b t:=(le_total s t).elim (hu hs ht) (hd ht hs)
  exact pos_of_mul_pos_right ((mul_pos (Real.exp_pos _) hp).trans_le hh) (Real.exp_pos _).le

theorem shadows (u:Flight p) (h:Joint.Regular J p D β) (hb:β.2=base p) (hz:D β=0):
    ∀t∈Icc 0 (J.time β),(p.field.eval (J.run β t)).2<rate u (J.run β t).2:=by
  let g:=J.run β
  let T:=J.time β
  have ht:=h.period_pos
  have hd {t:ℝ} (he:t∈Icc 0 T):HasDerivAt g (p.field.eval (g t)) t:=by
    simpa only [hb,original] using h.solution he
  have hh:∃t∈Icc 0 T,0<spread u (g t):=by
    by_contra! hn
    have hu:StrictMonoOn (fun t=>(g t).2) (Icc 0 T):=by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t he=>(hd he).continuousAt.snd.continuousWithinAt)
      intro t he
      have hv:=interior_subset he
      have hY:HasDerivAt (fun t=>(g t).2) (p.field.eval (g t)).2 t:=(hd hv).snd
      rw [hY.deriv]
      have hh:=h.upper t hv
      change 0<(g t).2 at hh
      linarith only [mul_nonpos_of_nonneg_of_nonpos hh.le (hn t hv),split u (g t),rate_pos u hh]
    have hA:=hu ⟨le_rfl,ht.le⟩ ⟨ht.le,le_rfl⟩ ht
    exact hA.ne (congrArg Prod.snd (h.closed hz).symm)
  have hs:=persisted (a:=pressureC u ∘ g) (b:=spread u ∘ g) ht
    (fun t he=>(pressure_cont u (h.upper t he)).comp (hd he).continuousAt)
    (fun t he=>spread_D u (hd he) (h.upper t he)) hh
  intro t he
  exact sub_pos.mp ((split _ _).trans_gt (mul_pos (h.upper t he) (hs t he)))
end Pitch
end Arc
end Arch

end Chambers.Ascend.Dune
