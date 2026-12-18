import CrowdWall261

/-! Two present marked nests in the one-direction
four-equilibrium chart. Strong such fields are regular
and have exactly one periodic image on each side. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Tests (Present Signed At)
open Offset (Raw)
variable {p : Raw} {m n : Plane} {f : Coeff}

theorem focal (h : At f m) : (tr f m)^2<4*det f m := by
  rcases h.showUp with ht|⟨G,hG,hs⟩
  · rw [field_trace] at ht
    rw [ht];linarith only [h.det]
  have hc : Binest.Circle f m G := ⟨hG,hs,h.zero⟩
  simpa only [Node.Focus,trace_jac,determinant_jac] using hc.focus

theorem lower_at (h : At p.make m) : At (opp p).make (-m) := by
  have a := opp_frame p
  rw [neg_one_smul] at a
  rw [show -m=act (-Id2) m+0 by ext <;> simp [act,Id2]]
  exact h.rev.push a

theorem damping (h : Oval p) (ha : At p.make m) (hy : 0<m.2) (hb : p.B≤0) : 0<p.d := by
  rcases ha.showUp with hh|hh
  · have hz := congrArg Prod.snd ha.zero
    simp [vel,hom,Raw.make] at hz
    have hx := neg_of_mul_neg_left (show m.1*m.2<0 by linarith only [hz,h.offset]) hy.le
    rw [field_trace] at hh
    simp [tr,Raw.make] at hh
    linarith only [hh,hx,mul_neg_of_pos_of_neg h.lo hx,mul_nonpos_of_nonpos_of_nonneg hb hy.le]
  exact h.damping hb hy (carries_iff.mpr hh)

theorem signed_low (h : condition p) (hz : vel p.make n=0) (hy : n.2<0) (ht : tr p.make n≠0) :
    Signed (field p.make) n (-1) := by
  have a := opp_frame p
  rw [neg_one_smul] at a
  have he : act (-Id2) n+0= -n := by ext <;> simp [act,Id2]
  apply signed_rev
  apply signed_push a
  rw [he]
  exact signed h.opp.1 h.opp.2.1 h.opp.2.2 (by rwa [opp_vel]) (neg_pos.mpr hy) (by simpa using ht)

structure Both (p : Raw) (m n : Plane) : Prop extends Oval p where
  full : Full p.make
  simple : SimpleZeros p.make
  top : At p.make m
  bot : At p.make n
  hiY : 0<m.2
  loY : n.2<0

namespace Both
variable (h : Both p m n)
include h
theorem ne : n≠m := fun e => (h.loY.trans h.hiY).ne (congrArg Prod.snd e)
theorem slope : 0<p.B := by
  by_contra! hh
  have hu := damping h.toOval h.top h.hiY hh
  have hv := damping h.toOval.opp (lower_at h.bot) (neg_pos.mpr h.loY) hh
  exact (neg_neg_of_pos hu).not_gt hv
theorem good : condition p := ⟨h.toOval,h.slope,h.full⟩
theorem focus {z : Plane} (hz : vel p.make z=0) (hv : (tr p.make z)^2<4*det p.make z) : z=m ∨ z=n :=
  Network.no_three_focal h.top.zero h.bot.zero hz (focal h.top) (focal h.bot) hv h.ne
theorem free : ¬circuit p.make := by
  apply no_loop h.good h.simple h.top
  intro z hz hf
  rcases h.focus hz hf with rfl|rfl
  · exact h.top.showUp
  exact h.bot.showUp
theorem high (ht : tr p.make m≠0) : Signed (field p.make) m 1 :=
  signed h.toOval h.slope h.full h.top.zero h.hiY ht
theorem low (ht : tr p.make n≠0) : Signed (field p.make) n (-1) :=
  signed_low h.good h.bot.zero h.loY ht
theorem trace : 0≤tr p.make m ∧ tr p.make n≤0 := by
  constructor
  · by_contra! ht
    exact absent h.toOval h.slope h.full h.top.zero h.hiY ht
      (carries_iff.mpr (h.top.showUp.resolve_left (fun he => ht.ne ((field_trace _ _).symm.trans he))))
  by_contra! ht
  obtain ⟨G,hG,hs⟩ := h.bot.showUp.resolve_left (fun he => ht.ne' ((field_trace _ _).symm.trans he))
  have hi := ((h.low ht.ne').2 _ hG hs).1
  rw [field_trace] at hi
  linarith
theorem around {G} (hG : (field p.make).PeriodicOrbit G) :
    FourCycles.Surrounds G m ∨ FourCycles.Surrounds G n := by
  obtain ⟨q,⟨hz,hd⟩,hh,_⟩ := FourCycles.periodic_orbit_mark hG
  rw [field_trace,field_det] at hd
  rcases h.focus ((field_eval _ _).symm.trans hz) hd with rfl|rfl
  · exact .inl hh
  exact .inr hh

theorem regular (ht : tr p.make m≠0) (hb : tr p.make n≠0) : p.make∈U := by
  apply (regular_iff _).mpr
  rintro (⟨z,hz,hn|⟨hd,he⟩⟩|hn|hn|hn)
  · exact h.simple z hz hn
  · rcases h.focus hz (by rw [he];linarith only [hd]) with rfl|rfl
    · exact ht he
    exact hb he
  · exact h.toOval.infinity hn
  · refine Capture.nonneutral_of_hyperbolic ?_ hn
    intro G hG
    rcases h.around hG with hs|hs
    · exact ((h.high ht).member ((field_eval _ _).trans h.top.zero) hG hs).2
    exact ((h.low hb).member ((field_eval _ _).trans h.bot.zero) hG hs).2
  exact h.free hn
end Both
end Chambers.Fence.Crowd