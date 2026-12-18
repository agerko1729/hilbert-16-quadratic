import CrowdLamp261
/-! Transport the unmarked traces, saddle placement and
marked positive detunings into the secant chart. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
variable {P : SecPair.Base} {c a b : ℝ} {f g : Coeff} {s : Plane}

theorem Dark.clock (h : Dark f 0) (hc : 0<c) : Dark (c • f) 0 := by
  intro z v hz hv he hf hp hq ht hu
  rw [vel,smul_hom] at he hf
  rw [smul_tr] at ht hu
  rw [smul_det] at hp hq
  exact h z v hz hv ((smul_eq_zero.mp he).resolve_left hc.ne') ((smul_eq_zero.mp hf).resolve_left hc.ne')
    (pos_of_mul_pos_right hp (sq_nonneg _)) (pos_of_mul_pos_right hq (sq_nonneg _))
    (nonpos_of_mul_nonpos_right ht hc) (nonpos_of_mul_nonpos_right hu hc)

structure Beacon (P : SecPair.Base) (f : Coeff) : Prop extends Lobe P where
  dark : Dark P.W 0
  side : 0≤landing P
  forced : Hatched P.W
  joined : Hopf.approaches f P.W

theorem Bow.placement (w : Lobe P) (hc : 0<c) {M A : Matrix2} {p : Offset.Raw} {m : Plane}
    (hM : 0<determinant M) (hpos : 0<determinant A) (hm : act M s=(1,0))
    (h : Pushes M 0 (c • g) P.W) (hk : Pushes A m g p.make) (ho : Model p)
    (hp : 0≤(act A s+m).2) : 0≤landing P := by
  have hi : Pushes (inv M) 0 P.W (c • g) := by simpa only [act_zero,neg_zero] using h.inverse
  have he : Map P p c⁻¹ (compose A (inv M)) m := by
    refine ⟨w,ho,inv_pos.mpr hc,?_,?_⟩
    · rw [det_comp];exact mul_pos hpos (det_inv_pos hM)
    simpa only [act_zero,zero_add] using (Inject.unscale hi hc).comp hk
  have hd:=he.depth_peg
  rw [act_comp,←hm,inv_act _ _ hM.ne'] at hd
  exact nonneg_of_mul_nonneg_right (hd ▸ mul_nonneg hp w.dp.le) (neg_pos.mpr he.down)

theorem Arrived.beacon (h : Arrived f) : ∃ P,Beacon P f := by
  obtain ⟨g,a,b,s,h,hg⟩ := h
  obtain ⟨P,c,M,w,hf,hc,hM,hp,hm⟩ := h.bow.normalize hg
  have he:=h.toShoots.toTurnBase
  refine ⟨_,w,?_,Bow.placement w hc hM he.direct hp hm he.push he.model h.side,?_,hf⟩
  · simpa only [act_zero,add_zero] using (h.dark.clock hc).push hm
  rw [hm.unique (change_spec _ _ _ hM.ne')]
  exact (h.hatched.scale hc).direct hM

theorem Lobe.hatched_zero (w : Lobe P) (hd : P.d=0) (hh : Hatched P.W) : 0<P.r := by
  let F:=fun t=>make (P.x+t) P.u P.r P.a
  have hc : Continuous F := by unfold F make;fun_prop
  have he : F 0=P := by simp [F,make_self]
  have ht : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 P) := by rw [←he];exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t,ht,w,h⟩ := (eventually_mem_nhdsWithin.and
    (ht.eventually (w.near.and ((SecPair.Base.contW.tendsto P).eventually hh.near)))).exists
  have hz : 0<(F t).d := by change 0<P.x+t+P.r;unfold SecPair.Base.d at hd;linarith only [hd,show 0<t from ht]
  exact w.rightward hz (w.born_sign hz h).le

theorem Beacon.flat (h : Beacon P f) (hd : P.d=0) : Landed f := by
  have hr:=h.toLobe.hatched_zero hd h.forced
  rcases h.side.eq_or_lt with he|he
  · exact h.toLobe.axis_join hr he.symm h.joined
  let F:=fun t=>make (P.x-t) P.u P.r P.a
  have hc : Continuous F := by unfold F make;fun_prop
  have ha : Continuous landing := by unfold landing SecPair.Base.a SecWeak.A SecPair.Base.x SecPair.Base.r SecPair.Base.u SecPair.Base.v;fun_prop
  have hh : F 0=P := by simp [F,make_self]
  have ht : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 P) := by rw [←hh];exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t,ht,w,hl,hf⟩ := (eventually_mem_nhdsWithin.and (ht.eventually (h.toLobe.near.and
    ((ha.continuousAt.eventually_const_lt he).and ((SecPair.Base.contW.tendsto P).eventually h.joined.near))))).exists
  have hz : (F t).d<0 := by change P.x-t+P.r<0;unfold SecPair.Base.d at hd;linarith only [hd,show 0<t from ht]
  exact w.from_right hr hz hl.le hf
end Chambers.Fence.Crowd
