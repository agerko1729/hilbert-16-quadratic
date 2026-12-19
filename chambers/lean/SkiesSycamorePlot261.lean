import SkiesSycamoreSimple261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Sycamore
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)
open Larch (Bank Proper Sap Grove)

variable {m:Plane} {I J L R:ℝ}
open FourCycles FourCycles.One.Stable
open FourCycles.Confinement (disk_return horiz)
open Vale (Core Under)

open FourCycles.Confinement FourCycles.Saddle
variable {G:Orbit}
theorem emerge (hp:Definite.Small p) (hb:0≤p.β) (hc:Cross p m x) (ht:p.field.trace m<0)
    (he:deriv (δ p.field m) x≤0):Area p:=by
  obtain ⟨G,hG,hP⟩:=hc.ray.orbit hc.zero hc.fix
  have hv:launch m x∈G∩markRay m:=hG.symm ▸ mem_singleton _
  have hg:=enclosed_good hc.surrounds hc.zero
  have hz:=periodic_inside hP.periodic hg (horiz p) hv.1
  have hm:=strong_orbit hP.periodic hc.zero (horiz p) ht.ne hz
  have ha:0<p.α:=by
    rcases Params.sign_of_upper_mark hp.range hc.pos ⟨G,hm⟩ with he|he|he
    · exact he.2
    · exact (ht.ne he.1).elim
    exact (he.1.not_ge ht.le).elim
  rw [delta_eq hc.ray hc.zero,sub_nonpos] at he
  have hk:=ChamberInputs.smaller_sink hp ha hb ⟨hg,ht⟩ hc.pos hz hP he
  obtain ⟨hu,hj⟩:=ChamberInputs.smaller_residues hp ha hb ⟨hg,ht⟩ hc.pos hz hP he
  exact Ascend.Basin.deep hk hu (fun _=>hj.le)
structure Plot (p:Params) (m:Plane):Prop where
  a:Area p
  q:0<p.q
  C:p.C<0
  zero:p.field.eval m=0
  pos:0<m.2
  opens:side p false
namespace Plot
variable (h:Plot p m)
include h
theorem sun:Sun p:=⟨h.a.pos,h.q,h.a.right,h.C,h.a.contrast⟩
theorem det:0<p.field.det m:=by
  rw [(axis_zero h.a h.zero).2.2.2.1]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos h.pos) (slope_neg p (h.a.bounds h.q) h.pos (.inr h.C.le))
theorem bay:Dune.Bay p m:=by
  refine ⟨h.sun,h.pos,h.zero,h.det,fun x hx he=>?_⟩
  apply h.a.same he h.zero hx h.pos _ h.det.le
  rw [(axis_zero h.a he).2.2.2.1]
  exact (mul_pos_of_neg_of_neg (neg_neg_of_pos hx) (slope_neg p (h.a.bounds h.q) hx (.inr h.C.le))).le
theorem simple:SimpleZeros (model p):=h.a.open_side h.zero h.pos h.det h.opens
theorem finite:(Limit.fixed (model p)).Finite:=Limit.simple_finite_fixed h.simple h.a.infinity
theorem all (hg:p.field.PeriodicOrbit G):Surrounds G m:=by
  obtain ⟨z,hz,hs⟩:=encloses hg
  rcases (axis_zero h.a hz).1.lt_or_gt with hy|hy
  swap
  · exact (h.a.same hz h.zero hy h.pos (by
      rw [(axis_zero h.a hz).2.2.2.1]
      exact (mul_pos_of_neg_of_neg (neg_neg_of_pos hy) (slope_neg p (h.a.bounds h.q) hy (.inr h.C.le))).le) h.det.le) ▸ hs
  have hn:z≠m:=fun e=>hy.not_ge (e.symm ▸ h.pos.le)
  have ht:=h.a.other_trace hz h.zero h.pos h.det.le hn
  have hm:z∈p.field.marks:=⟨G,strong_orbit hg hz (horiz p) ht hs⟩
  have he:=(p.flipConjugacy h.a.pos.ne').mark hm
  have hv:0<(p.flipPoint z).2:=div_pos (neg_pos.mpr hy) h.a.pos
  have hh:=(regular_nest (p.flipped_range h.a.range) hv).matched he
  exact (no_second_match h.a.pos h.q h.a.right h.a.theta h.a.alpha (h.a.top h.C) hh).elim
theorem hyper (hw:Banked p m I J) (hg:p.field.PeriodicOrbit G):p.field.hyperbolic G:=by
  have hs:=h.all hg
  obtain ⟨u,_,hu,he⟩:=launches hg hs
  have hr:=disk_return hg hs h.zero (horiz p) hu (he true) _ ⟨hu,le_rfl⟩
  have hv:=periodic_fixed hg hs h.zero (horiz p) hu (he true)
  have hne:=hw.simple h.a ⟨h.zero,h.pos,hr,hv⟩
  rw [delta_eq hr h.zero,sub_ne_zero] at hne
  obtain ⟨Γ,hΓ,hP⟩:=hr.orbit h.zero hv
  have hmem:launch m (u true)∈Γ∩markRay m:=hΓ.symm ▸ mem_singleton _
  rw [hg.eq_of_mem hP.periodic (he true) hmem.1]
  exact ⟨_,_,hP,hne⟩
theorem regular (hw:Banked p m I J) (he:¬circuit (model p)):model p∈U:=by
  apply (regular_iff _).mpr
  rintro (he|he|he|hf)
  · exact h.a.finite h.simple h.zero hw.sink.ne h.pos h.det he
  · exact h.a.infinity he
  · apply Capture.nonneutral_of_hyperbolic _ he
    simp only [model_field];exact fun G hG=>h.hyper hw hG
  exact he hf
theorem with_signs (hw:Banked p m I J):Under p m I J:=
  ⟨h.a.toIndex,h.a.pos,(h.a.theta.trans h.a.back).le,h.zero,h.pos,hw.sink,h.det,⟨false,h.opens⟩,
    hw.ij,fun x hx=>hw.core.2.1 x ⟨hw.left.trans_le hx.1,hx.2⟩,hw.up,hw.core.2.2⟩
end Plot
end Chambers.Skies.Median.Haven.Sycamore