import AscendDuneLimit261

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
namespace Gulf
open Duets (Cold)
open Fence.Port (go)
variable {t : ℝ} {P : Positive.Profile}

structure Rail (c : Params) (P : Positive.Profile) : Prop extends Cold c P where
  below : Fence.Two.Below c
  sink : P.d<0
  flight : Nonempty (Saddle.Flights c)

structure Desk (c : Params) (m : Plane) : Prop extends Good c where
  well : Well c m
  shape : ∃P,Cold c P
  trace : c.field.trace m≤0

theorem start (h : Backing n true c m z) (hn:n≠0) (ht:c.θ<0) : ∃P,Rail c P := by
  have hu := h.toSun.large ht
  have hv := h.toGlass.mark hn
  obtain ⟨⟨a,ha,hd⟩,_⟩ := ChamberInputs.larger_sink_curvature h.pos h.left h.k_pos ht h.good.away.le h.up h.signed hv
  have hs := (div_pos_iff_of_pos_right (add_pos zero_lt_one h.pos)).mp h.good.away
  change 0<c.R (-1) at hs
  have hh : 1<a.S := by
    rw [(Fence.Two.levels ha).2] at hs
    exact sub_pos.mp (pos_of_mul_pos_right hs (mul_pos a.u_pos (add_pos a.ρ_pos zero_lt_one)).le)
  obtain ⟨G,hG⟩ := hv
  exact ⟨a,⟨hu,ha,hd.le,hh⟩,Duets.pure_below hu h.pure hs,hd,(Saddle.regular_nest hu.hp h.up).flight G hG⟩

theorem rear (h : LargerSide c) : ∃z:Plane,z.2<0 ∧ c.field.eval z=0 := by
  obtain ⟨m,hz,hy⟩ := Duets.find_zero h.mirror
  let u := c.flipped.flipConjugacy h.mirror.pos.ne'
  have ht := u.equilibrium hz
  change c.flipped.flipped.field.eval (c.flipped.flipPoint m)=0 at ht
  rw [c.flipped_flipped h.pos.ne'] at ht
  exact ⟨_,div_neg_of_neg_of_pos (neg_neg_of_pos hy) h.mirror.pos,ht⟩

theorem desk (w : Well c m) (s : Cold c P) (hb : Fence.Two.Below c) (ht : c.field.trace m≤0) : Desk c m := by
  have hk : 0<c.k := sub_pos.mpr s.right
  have hl := s.left
  have hC : c.C<0 := by
    have ht := s.theta
    unfold Params.θ at ht
    exact (le_add_of_nonneg_right (by positivity)).trans_lt ht
  have hc : Sun c := ⟨s.pos,s.left,s.right,hC,s.contrast⟩
  refine ⟨⟨hc,?_,s.beta,rear w.region⟩,w,⟨_,s⟩,ht⟩
  intro x he
  rw [←evalu] at he
  rw [←determinant]
  obtain ⟨hn,_,hv,hd,_⟩ := station hc he
  rcases hn.lt_or_gt with hy|hy
  · have hr : x.2< -1 := lt_of_not_ge (fun ha => (hb _ ⟨ha,hy⟩).ne' hv)
    rw [hd]
    exact mul_pos (neg_pos.mpr hy) (s.negative hr hv)
  rw [w.unique x hy he];exact w.positive

namespace Rail
variable (h : Rail c P)
include h
theorem front : c.R c.A<0 := neg_pos.mp (h.toCold.straight h.sink).const
theorem side_go (t : ℝ) : LargerSide (go c t) := by
  rw [Fence.Port.goes]
  exact ⟨h.pos,h.left,h.right,h.contrast,h.theta⟩
theorem stage (ht : t∈Icc 0 1) : ∃m,Desk (go c t) m := by
  obtain ⟨v⟩ := h.flight
  have hs := h.toCold.straight h.sink
  have hh := Conditions.of_match h.repr h.sink v
  have hr := h.side_go t
  obtain ⟨m,he,hm⟩ := Duets.find_zero hr
  have hk := hs.mark_bounds h.repr v hh ht hm.le he
  have hw : Well (go c t) m := ⟨hr,hm,he,hk.2.1,fun z hy hz =>
    hs.marks_equal h.repr v hh ht hy.le hm.le hz he⟩
  have hu : (go c t).R (go c t).A≤0 := by
    have hα : 0≤(go c t).α := (hs.alpha_eq t).symm ▸ mul_nonneg (sub_nonneg.mpr ht.2) (div_pos (neg_pos.mpr h.front) (add_pos zero_lt_one h.pos)).le
    exact neg_nonneg.mp (by simpa only [zero_mul] using (le_div_iff₀ (add_pos zero_lt_one hr.pos)).mp hα)
  have hp : Positive.correction (go c t) 0<0 := by
    rw [go,hs.correction,Fence.Port.eval_lift]
    exact (sub_le_self _ (mul_nonneg ht.1 (neg_pos.mpr h.front).le)).trans_lt h.toCold.corner
  obtain ⟨a,ha⟩ := Duets.cold hr hu (h.toCold.beta.trans_le (hs.beta ht.1)) hp
  exact ⟨m,desk hw ha (Fence.Port.below_go h.below h.front.le ht.1) hk.2.2⟩
end Rail
end Gulf
end Chambers.Ascend.Dune
