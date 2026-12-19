import AscendDunePhase261
import AscendPhase261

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
open FourCycles.Focus.General (slice phase D6_slice D8_slice multiplier)
open Bautin (model)
open Focused (u v strength a b)
namespace Rest
variable {p : Params} (h : Rest p)
include h
variable (hz : Hopf.first (model p) (vertex p)=0)
variable (hg:0<p.θ)
include hz hg

theorem below : p.q<u p := by
  have he := h.first
  rw [hz,mul_zero,eq_comm,mul_eq_zero] at he
  have hx := he.resolve_left h.range.1.ne'
  have hk := h.k_pos
  have hA := h.range.1
  have hv := mul_pos (show 0<p.k*(1+p.A)^2 by positivity) hg
  have ht : p.q*p.A-p.k<0 := by
    unfold score at hx
    exact neg_of_mul_neg_left (by linarith only [hv,hx]) h.away.le
  unfold u
  rw [lt_div_iff₀ (by positivity)]
  unfold Params.k at ht
  linarith only [ht]

theorem third (hs : strength p=5) :
    Hopf.second (model p) (vertex p)=0 ∧ 0<Hopf.third (model p) (vertex p) := by
  have he : multiplier (a p) (b p) (u p) (v p) 5=45*((a p)^2-4*(u p)^2) := by
    unfold multiplier b
    rw [hs]
    ring
  have hu := h.strengthU
  rw [hs] at hu
  have hv : a p< -(2*u p) := by unfold a;linarith only [hu,h.below hz hg]
  have hn : 0<(a p)^2-4*(u p)^2 := by
    nlinarith only [mul_neg_of_pos_of_neg h.ub.1 (sub_neg.mpr hv),sq_nonneg (a p+2*u p)]
  constructor
  · rw [Hopf.second,model_field,h.oscillator,h.sliced hz,D6_slice,hs]
    ring
  rw [Hopf.third,model_field,h.oscillator,h.sliced hz,D8_slice,hs,he]
  have := h.phase_pos hz
  positivity

end Rest
end Chambers.Ascend.Dune