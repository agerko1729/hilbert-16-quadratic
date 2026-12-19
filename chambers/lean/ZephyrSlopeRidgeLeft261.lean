import ZephyrSlopeRidgeBar261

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

namespace Ridge
open Joint (Maps)
variable {J:Maps} {D:Point→ℝ} {β:Point} {z:ℝ} 
theorem left (w:Bar p z) (h:Joint.Regular J p D β) (hb:β.2=base p) (hz:D β=0)
    (ht:t∈Icc 0 (J.time β)):(J.run β t).1≤line p z (J.run β t).2:=by
  let A:=J.run β
  let T:=J.time β
  let f:=fun t=>(A t).1-line p z (A t).2
  let a:=fun t=>(p.field.eval (A t)).1-rate p z*(p.field.eval (A t)).2
  have hd(t:ℝ)(ht:t∈Icc 0 T):HasDerivAt A (p.field.eval (A t)) t:=by
    have he:=h.solution ht;rw [hb,original] at he;exact he
  have hx (t) (h:t∈Icc 0 T):HasDerivAt (fun t=>(A t).1) (p.field.eval (A t)).1 t:=(hd t h).fst
  have hy (t) (h:t∈Icc 0 T):HasDerivAt (fun t=>(A t).2) (p.field.eval (A t)).2 t:=(hd t h).snd
  have ha(t:ℝ)(ht:t∈Icc 0 T):HasDerivAt f (a t) t:=
    (hx _ ht).fun_sub ((((hy _ ht).const_mul (rate p z)).const_add (anchor p z)))
  have he(t:ℝ)(ht:t∈Icc 0 T)(hx:f t=0):a t<0:=by
    have h₁:A t=(line p z (A t).2,(A t).2):=Prod.ext (sub_eq_zero.mp hx) rfl
    unfold a;rw [h₁]
    exact w.cross (h.upper _ ht)
  have heq:A T=A 0:=h.closed hz
  obtain ⟨s,hs,h₀⟩:=exists_deriv_eq_zero (f:=fun t=>(A t).2) h.period_pos
    (fun _ ht=>(hy _ ht).continuousAt.continuousWithinAt) (congrArg Prod.snd heq.symm)
  have hS:=Ioo_subset_Icc_self hs
  rw [(hy _ hS).deriv,Params.field_eval] at h₀
  have h₁:0<(A s).2:=h.upper _ hS
  have h₂:0<p.A/(1+2*p.q):=by have :=w.pos;have :=w.left;positivity
  have h₃:f s≤0:=by
    apply sub_nonpos.mpr
    have h₄:(A s).1<0:=neg_of_mul_neg_left (by dsimp only at h₀;linarith only [h₀,h₂]) h₁.le
    exact (h₄.trans (w.top h₁)).le
  have hT:f T<0:=Barriers.fence (fun _ hu=>ha _ (Icc_subset_Icc_left hs.1.le hu)) h₃
    (fun _ hu=>he _ (Icc_subset_Icc_left hs.1.le hu)) T ⟨hs.2,le_rfl⟩
  have hv:f 0<0:=by unfold f at hT;rw [heq] at hT;exact hT
  apply sub_nonpos.mp
  rcases ht.1.eq_or_lt with he|hh
  · rw [←he];exact hv.le
  exact (Barriers.fence ha hv.le he _ ⟨hh,ht.2⟩).le
end Ridge
end Zephyr.Slope
end Chambers.Ascend.Dune
