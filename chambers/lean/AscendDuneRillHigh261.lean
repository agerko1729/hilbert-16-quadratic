import AscendDuneRillRate261
import AscendDuneRillLow261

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

theorem PD (p:Params) (hy:y≠0):HasDerivAt (P p) (Rock.K p y) y:=by
  rw [expand' hy]
  have h:=hasDerivAt_id' y
  have hs:=(((((h.const_add 1).const_mul p.C).add_const (D₁ p)).fun_add
    ((hasDerivAt_const y (D₁ p-E₁ p)).fun_div h hy)).fun_sub
    ((hasDerivAt_const y (E₁ p)).fun_div (h.fun_pow 2) (pow_ne_zero _ hy)))
  have he:=hs.congr_of_eventuallyEq (show P p=ᶠ[𝓝 y] _ from
    (continuousAt_id.eventually_ne hy).mono (fun t ht=>expand ht))
  apply he.congr_deriv
  field_simp;ring
theorem rear_P (h:Good p) (he:p.α=0) (hy:y∈Ico (-1:ℝ) 0):P p y<p.β:=by
  have hu:0<p.R (-1):=(div_pos_iff_of_pos_right (add_pos zero_lt_one h.pos)).mp h.away
  have hv:0<p.R y:=by
    rcases hy.1.eq_or_lt with rfl|hh
    · exact hu
    exact Dune.rise h.pure hy.2 hh hu.le
  rw [force h.toSun hy.2.ne,he,zero_mul,sub_zero] at hv
  exact sub_neg.mp (neg_of_mul_pos_right hv (sub_nonpos.mpr (hy.2.trans h.pos).le))
theorem low (h:Sun p) (hs:center p≤s):0≤lo (point p s):=by
  change 0≤(1+p.q)*s-p.k
  exact sub_nonneg.mpr ((div_le_iff₀ (add_pos zero_lt_one h.left)).mp hs |>.trans_eq (mul_comm ..))
theorem pass (h:Sun p) (ht:0<p.θ) (hu:Reed p s) (hv:center p≤s)
    (hx:∀ᶠ t in 𝓝[>] s,Good (point p t)):Good (point p s):=by
  let c:=point p s
  let k:=seed h ht hu
  by_cases he:0≤hi c
  · exact k.mid (low h hv) he
  have hd:swing c<0:=by
    rw [swing_value k.toSun]
    exact div_neg_of_neg_of_pos (lt_of_not_ge he) (add_pos zero_lt_one k.pos)
  have hb:c.β=depth p s:=(Arch.zeros h hu.pos).2
  let F:=fun y t=>depth p t-P (point p t) y
  have hD y:HasDerivAt (F y) (speed c c.A-rate c y) s:=(speedD hu).fun_sub (rateD p s y)
  have hP y (hy:y∈Ico (-1:ℝ) 0):∀ᶠt in 𝓝[>] s,0<F y t:=by
    filter_upwards [hx] with t hg
    obtain ⟨he,hr⟩:=Arch.zeros (b:=depth p t) h (show 0<t from hg.pos)
    exact sub_pos.mpr ((rear_P hg he hy).trans_eq hr)
  have hge y (hy:y∈Ico (-1:ℝ) 0):P c y≤c.β:=by
    have he:0≤F y s:=ge_of_tendsto ((hD y).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ((hP y hy).mono fun _ h=>h.le)
    rw [hb];exact sub_nonneg.mp he
  refine k.slim.bay (k.course.entry (low h hv)) (fun y hy hh=>k.course.inside hy (hh.trans k.pos) hh.ne ?_)
  refine lt_of_le_of_ne (hge y ⟨hy,hh⟩) ?_
  intro he
  have h₁:-1<y:=lt_of_le_of_ne hy (by
    intro hv;subst y;unfold P at he
    have hn:c.β=0:=by linarith only [he]
    exact k.away.ne' hn)
  have hm:IsLocalMax (P c) y:=by
    filter_upwards [Ioo_mem_nhds h₁ hh] with z hz
    exact (hge z (Ioo_subset_Ico_self hz)).trans_eq he.symm
  have hf:Rock.K c y=0:=(PD c hh.ne).deriv.symm.trans hm.deriv_eq_zero
  have hr:=neg_of_mul_pos_right (k.rise hh he hf) hd.le
  have h₀:F y s=0:=sub_eq_zero.mpr (hb.symm.trans he.symm)
  have hg:=eventually_nhdsWithin_sign_eq_of_deriv_pos
    (show 0<deriv (fun t=>-F y t) s by rw [(hD y).fun_neg.deriv];exact neg_pos.mpr hr) (by simp [h₀])
  obtain ⟨t,ht,h₁,h₂⟩:=(eventually_mem_nhdsWithin.and ((hP y ⟨hy,hh⟩).and (hg.filter_mono nhdsWithin_le_nhds))).exists
  exact (neg_neg_of_pos h₁).not_ge (sign_eq_one_iff.mp (h₂.trans (sign_pos (sub_pos.mpr ht)))).le

end Stream.Rill
end Chambers.Ascend.Dune
