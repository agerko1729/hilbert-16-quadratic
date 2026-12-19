import SkiesMiddleJoined261
import SctMenace261

/-! A single source nest on a regular field excludes any
finite outer wall after a one-sided rotation. Only the
local count at the marked zero is needed here. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Wheel Trine
open Node.Elliptic (Trap)
variable {f g k : Coeff} {K : Set Plane}
structure Start (g : Coeff) : Prop where
  rotor : Rotor g
  det : 0<Chambers.det g 0
  trace : 0<tr g 0
  reg : g∈U
  one : (sizes g 0).2=1
theorem Start.trap (h : Start g) : Trap g :=
  Sct.trapped (Sct.regular_forced h.reg h.rotor.base (h.one.trans_ne one_ne_zero)) h.rotor h.det
theorem Start.conflict (h : Start g) (ha : Advance g k) (hg : Guard k K)
    (hh : ∀ᶠ t in 𝓝[>] (0:ℝ), Sct.Inside (bias g (2*t)) K) : False := by
  have hl:=regular_of_mem h.reg
  have hs:=simple_of_mem h.reg
  have he:=((Wheel.noPair_near h.reg h.rotor.base h.one.le).and
    ((Zeros.leading_persists hl).and ((Zeros.simple_persists hl hs).and (nearby hl hs h.det))))
  have hv:=(bias_limit g 1).eventually he
  simp only [one_mul] at hv
  obtain ⟨t,ht,⟨hn,hL,hS,_,hd⟩,H,hH,hR,p,hp,hp',hv⟩ := (eventually_mem_nhdsWithin.and (hv.and hh)).exists
  rw [bias_spin] at hv
  have ht' : 0<tr (bias g t) 0 := by rw [bias_tr];exact add_pos h.trace (mul_pos two_pos ht)
  have hb := (h.rotor.biased t).base
  have hc := (ha.conflict_tilt hg ht hH hR hp hp' hv h.rotor ht' hL.1 hS hd).self_of_nhds
  rw [tilt_base] at hc;exact hc (hn hb)

theorem Start.forward (h : Start g) (ha : Advance g k) (hk : Rotor k) (hd : 0<Chambers.det k 0) :
    Safe k 0 ∧ Trap k := by
  have hl := regular_of_mem h.reg
  have hs := simple_of_mem h.reg
  refine ⟨?_,h.trap.motion h.rotor hl hs h.det h.trace.le hk ha⟩
  intro K hg hs'
  have hK := hg.guard hk hd
  apply h.conflict ha hK
  filter_upwards [self_mem_nhdsWithin,(bias_limit g 2).eventually
    ((h.trap.birth h.rotor hl hs h.det).and (nearby hl hs h.det))]
    with t ht hh
  have hz := (h.rotor.biased (2*t)).base
  have ht' : 0<tr (bias g (2*t)) 0 := by rw [bias_tr];exact add_pos h.trace (mul_pos two_pos (mul_pos two_pos ht))
  obtain ⟨H,hH,hm⟩ := (hh.1 ⟨hz,ht'⟩).self_of_nhds hz
  exact Sct.inside hK hs' ha h.rotor hh.2.2 hH hm

variable {w : Data} {t : ℝ} (h : w.Roots)
include h
theorem core_vel (x : Plane) : vel (core w) x=vel w.f (x+w.q) := by
  have he := (move h).forward (x+w.q)
  simpa [act_id,add_assoc] using he
theorem advance (ht : t≤0) : Advance (core w) (core (w.skew t)) := by
  refine ⟨fun x=>?_,fun x he=>?_⟩
  · rw [core_vel h,core_vel (h.turn t),show (w.skew t).q=w.q from rfl,h.tilt,wedge_flip,vel,vel,Chart.Tilt.sign]
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg ht (sq_nonneg _))
  rw [core_vel (h.turn t),show (w.skew t).q=w.q from rfl,h.tilt] at he
  rw [core_vel h]
  exact (Chart.Tilt.fixed _ _).subset he
theorem starts (ht : 0<tr w.f w.q) (hg : w.f∈U) (ho : (sizes w.f w.q).2=1) : Start (core w) := by
  have hv : occupied w.f w.q := Set.encard_pos.mp (show 0<(sizes w.f w.q).2 by rw [ho];exact zero_lt_one)
  have hf := core_rotor h (occupied_focus hv).2
  have hs := congrArg Prod.snd ((move h).sizes_eq w.q)
  rw [act_id,add_neg_cancel,ho] at hs
  exact ⟨hf,h.marked.2.1.2.trans_eq (track h).2.symm,ht.trans_eq (track h).1.symm,(move h).regular.mpr hg,hs.symm⟩
end Chambers.Skies.Median