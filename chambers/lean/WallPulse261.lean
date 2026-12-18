import WallKick261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold.Wall.Params
open Chambers.Affine Cut
variable {p:Params} {z:ℝ} {x:Plane} {f:Coeff}
namespace Track
variable (h:Track p) (he:Edge f (p.point z)) (hs:p.num<0)
include h he hs
theorem ready:Air (p.base z):=(h.stop he).air (h.toCore.toSeed.signEq.mpr hs)
theorem room_sky (hx:x∈sky (p.base z)):p.room z x:=⟨(h.ready he hs).ne hx,(h.ready he hs).free hx⟩
theorem bill_good (hx:x∈sky (p.base z)) :
    0≤wedge (p.effect z (p.vector z) x) (vel (p.base z).W x) ∧
    (x≠(1,0) → Rich.Z p.m x≠0 → 0<wedge (p.effect z (p.vector z) x) (vel (p.base z).W x)):=by
  have hh:=h.lift_bill (h.room_sky he hs hx)
  rw [h.pay_frame] at hh
  have hv:=h.toCore.toSeed.cost_pos
  have hc:=h.strength_pos hs
  have hj:=sub_pos.mpr (h.clear he hs hx)
  have hl:=sky_angle hx
  have hy:0≤1-Rich.Z p.m x:=sub_nonneg.mpr (hl.weak h.between.1 h.between.2)
  constructor
  · apply nonneg_of_mul_nonneg_right _ hv
    rw [hh];exact mul_nonneg (mul_nonneg (mul_nonneg hc.le (sq_nonneg _)) hy) hj.le
  intro hn hz
  apply pos_of_mul_pos_right _ hv.le
  rw [hh];exact mul_pos (mul_pos (mul_pos hc (sq_pos_of_ne_zero hz))
    (sub_pos.mpr (hl.strict hn h.between.1 h.between.2))) hj
theorem local_kick (hx:x∈sky (p.base z)):
    ∀ᶠ t:ℝ×Plane in 𝓝 (0,x),t.2∈sky (p.base z) → 0<t.1 → checked (p.base z) (p.dpoint z) (p.kick z t.1) t.2:=by
  let P:=p.base z
  have hv:=h.room_sky he hs hx
  by_cases hz:Rich.Z p.m x=0
  · have hn:x≠(1,0):=by rintro rfl;simp [Rich.Z] at hz
    have hy:x.2≠0:=by intro ht;simp [Rich.Z,ht] at hz;exact hv.1 (Prod.ext hz ht)
    have hh:0<bonus P p.m x:=by
      rw [bonus_eq (by unfold Hold.axis Rich.Z at *;linarith only [hz])]
      exact sky_spin hx (h.ready he hs).apart hv.1 hn
    have hc:Continuous (fun t:ℝ×Plane=>t.2.2^2*bonus P p.m t.2):=by
      unfold bonus Hold.axis Glide.divF Glide.F Glide.Q Glide.T Glide.I;fun_prop
    filter_upwards [(hc.continuousAt (x:=(0,x))).eventually_const_lt (mul_pos (sq_pos_of_ne_zero hy) hh)] with t ht hm hk
    have hw:=h.room_sky he hs hm
    refine ⟨hw.go _,.inl ?_⟩
    change 0<wedge (p.effect z _ _) _
    rw [hw.effect_eq,joint,show ∀a b c:Plane,wedge (a+t.1 • b) c=wedge a c+t.1*wedge b c by intros;simp [wedge];ring,hw.amended]
    exact add_pos_of_nonneg_of_pos (h.bill_good he hs hm).1 (mul_pos hk ht)
  let F:=fun t:ℝ×Plane=>(P,t.2,p.joint z t)
  have hc:ContinuousAt F (0,x):=continuousAt_const.prodMk (continuousAt_snd.prodMk hv.cjoint)
  have ht:complete P x (p.joint z (0,x)):=by
    simp only [joint,zero_smul,add_zero]
    rcases eq_or_ne x (1,0) with rfl|hn
    · rw [effect,peg_reaction];exact (h.vertical hs).corner h.height
    exact .inl ((h.bill_good he hs hx).2 hn hz)
  filter_upwards [hc.tendsto.eventually (open_complete.eventually_mem (show F (0,x)∈_ from ht))]
    with t ht hm _
  have hw:=h.room_sky he hs hm
  refine ⟨hw.go _,?_⟩
  change complete _ _ (p.effect z (p.kick z t.1) t.2)
  rw [hw.effect_eq];exact ht
theorem push:∃V:Plane→Plane,Cut.vertical (p.base z) (V (1,0)) ∧ ContDiffAt ℝ 1 V (1,0) ∧
    ∀x∈sky (p.base z),checked (p.base z) (p.dpoint z) V x:=by
  have hv:∀ᶠe in 𝓝 (0:ℝ),∀x∈sky (p.base z),x∈sky (p.base z) → 0<e →
      checked (p.base z) (p.dpoint z) (p.kick z e) x:=
    (sky_compact (h.ready he hs).high).eventually_forall_of_forall_eventually fun _ hx=>h.local_kick he hs hx
  obtain ⟨e,hp,hh⟩:=((show ∀ᶠe in 𝓝[>] (0:ℝ),0<e from self_mem_nhdsWithin).and
    (hv.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨p.kick z e,by rw [Params.peg];exact h.vertical hs,h.room_corner.go e,fun x hx=>hh x hx hx hp⟩
end Track
end Chambers.Sct.Hold.Wall.Params