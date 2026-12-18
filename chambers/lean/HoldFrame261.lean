import HoldRider261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Node.Elliptic
variable {f g:Coeff} {c:ℝ} {M:Matrix2}
theorem plus_scale (h:f∈Hopf.plus) (hc:0<c):c • f∈Hopf.plus:=by
  constructor
  · rw [vel,smul_hom,show hom f 0 1=0 from h.1,smul_zero]
  rw [smul_tr];exact mul_pos hc h.2
theorem Held.scale (h:Held f) (hc:0<c):Held (c • f) :=by
  obtain ⟨B,hB,hc',hh⟩:=h
  refine ⟨B,hB,?_,?_⟩
  · intro p hp he
    rw [vel,smul_hom] at he
    exact hc' p hp ((smul_eq_zero.mp he).resolve_left hc.ne')
  have hw:Tendsto (fun k:Coeff=>c⁻¹ • k) (𝓝 (c • f)) (𝓝 f):=by
    have hs:Continuous (fun k:Coeff=>c⁻¹ • k):=by fun_prop
    simpa only [inv_smul_smul₀ hc.ne'] using hs.tendsto (c • f)
  filter_upwards [hw.eventually hh] with k hh hk
  obtain ⟨G,hg,hs,hm⟩:=hh (plus_scale hk (inv_pos.mpr hc))
  refine ⟨G,?_,hs,hm⟩
  have he:=(clockChange (c⁻¹ • k) c hc.ne').periodic hg
  change (field (c • c⁻¹ • k)).PeriodicOrbit (id '' G) at he
  rwa [smul_inv_smul₀ hc.ne',image_id] at he
theorem Held.push (h:Held f) (b:Pushes M 0 f g):Held g:=by
  let Q:=change (inv M) 0
  have hi:=b.inverse
  rw [act_zero,neg_zero] at hi
  have hm:=hi.nonsingular
  have he : Q g=f := (change_spec _ _ g hm).unique hi
  have c : Continuous Q := change_cont continuous_const continuous_const continuous_id (fun _ => hm)
  have hq : Tendsto Q (𝓝 g) (𝓝 f) := he ▸ c.tendsto g
  let v:=b.conjugacy.map
  have hv:v 0=0:=by change act M 0+0=0;rw [act_zero,add_zero]
  obtain ⟨B,hB,hc,hh⟩:=h
  refine ⟨v '' B,hB.image v.continuous,?_,?_⟩
  · rintro p ⟨q,hq,rfl⟩ he
    rw [hc q hq ((frame_zeros b q).mp he),hv]
  filter_upwards [hq.eventually hh] with k hh hk
  have hu := change_spec (inv M) 0 k hm
  obtain ⟨G,hg,hs,hx⟩:=hh (plus_push hk hu)
  have hj:Pushes M 0 (Q k) k:=by
    have hz:=hu.inverse
    have hq : inv (inv M)=M := calc
      _ = compose (inv (inv M)) (compose (inv M) M) := by rw [inv_comp M b.nonsingular,comp_id]
      _ = M := by rw [←associate,inv_comp _ hm,id_comp]
    rwa [act_zero,neg_zero,hq] at hz
  have hh:⇑hj.conjugacy.map=⇑v:=rfl
  refine ⟨v '' G,?_,image_mono hs,?_⟩
  · have hz:=hj.conjugacy.periodic hg; rw [hh] at hz;exact hz
  have hz:=FourCycles.Conjugacy.surrounds_map v hx
  rwa [hv] at hz
end Chambers.Wheel