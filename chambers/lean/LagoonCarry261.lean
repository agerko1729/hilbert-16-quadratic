import LagoonBeam261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon
variable {A:Matrix2} {P:Base}
theorem scaled_push (hh:Pushes A 0 f g) (s:ℝ):Pushes A 0 (s • f) (s • g):=by
  apply Binest.push_vel hh.nonsingular
  intro p
  rw [show vel (s • g) _=s • vel g _ from smul_hom ..,hh.forward,show vel (s • f) _=s • vel f _ from smul_hom ..]
  ext <;>simp [act]<;>ring
theorem inv_push (h:Pushes A 0 (s • f) g) (hs:s≠0):Pushes (inv A) 0 (s⁻¹ • g) f:=by
  have hi:=h.inverse
  simp only [act_zero,neg_zero] at hi
  simpa only [inv_smul_smul₀ hs] using scaled_push hi s⁻¹
theorem uniform_pull (h:Pushes A 0 (s • f) g) (hs:s≠0) (hk:Uniform g):Uniform f:=by
  let L:=fun f:Coeff=>change A 0 (s • f)
  have hc:Continuous L:=change_cont continuous_const continuous_const (by fun_prop) (fun _=>h.nonsingular)
  have he:L f=g:=(change_spec _ _ _ h.nonsingular).unique h
  have hg:Tendsto L (𝓝 f) (𝓝 g):=he ▸ hc.tendsto f
  filter_upwards [hg.eventually hk] with y hy hz p hp
  have ha:Pushes A 0 (s • y) (L y):=change_spec _ _ _ h.nonsingular
  have hv:Tests.At (s • y) p:=by
    refine ⟨?_,?_,?_⟩
    · rw [vel,smul_hom,←vel,hp.zero,smul_zero]
    · rw [smul_det];exact mul_pos (sq_pos_of_ne_zero hs) hp.det
    let k:=clockChange y s hs
    have he:(field (s • y)).trace (k.map p)=k.scale*(field y).trace p:=by
      rw [field_trace,field_trace];exact smul_tr _ _ _
    exact hp.showUp.map k he
  have he:=hy (by simpa [act_zero] using forward ha hz) _ (hv.push ha)
  exact inj ha (by simpa only [add_zero,act_zero] using he)
theorem simple_pull (h:Pushes A 0 (s • f) g) (hg:SimpleZeros g):SimpleZeros f:=by
  intro p hp he
  have hi:=(h.eigenvalues p).2
  rw [smul_det,he,mul_zero,add_zero] at hi
  exact hg _ (forward h hp) hi
theorem tag_scale (f:Coeff) (s:ℝ) (hs:s≠0) (he:leadingTag (s • f)=0):leadingTag f=0:=by
  have hh:leadResultant (s • f)=s^4*leadResultant f:=by simp [leadResultant,Binary.resultant];ring
  change (if leadResultant (s • f)<0 then _ else 0)=0 at he
  change (if leadResultant f<0 then _ else 0)=0
  rw [hh] at he
  by_cases hp:leadResultant f<0
  · rw [ite_eq_left (mul_neg_of_pos_of_neg (by positivity) hp)] at he
    split_ifs at he;norm_num at he
  rw [ite_eq_right hp]
theorem port_pull (h:Pushes A 0 (s • P.W) g) (hs:s≠0) (hd:0<determinant A)
    (hp:Port g) (he:Sector g):Port P.W:=
  ⟨SecWeak.rotor ..,by rw [Base.W,(SecWeak.origin ..).2.2];norm_num,
    simple_pull h hp.simple,fun hv=>hp.inf (h.infinity (scale_badInfinity _ hv)),
    tag_scale _ _ hs (he.pull h hd).infty.2.2,uniform_pull h hs hp.uniform⟩
theorem clean_pull (h:Pushes A 0 (s • f) g) (hs:0<s) (hp:Port f) (ht:tr f 0=0) (hc:Hopf.Clean g 0):Hopf.Clean f 0:=by
  refine ⟨hp.rotor.base,hp.positive,ht,hp.simple,hp.inf,fun hv=>hc.nocircuit (h.orbital.carry_circuit (scale_circuit hs hv)),?_,hp.only.only⟩
  intro z T hz
  obtain ⟨w,S,hw,_⟩:=Lift.of_periodic (h.conjugacy.periodic ((clockChange _ _ hs.ne').periodic hz.projects))
  exact hc.no_orbit w S hw
end Lagoon
namespace Sheet.Site
variable {a:Sheet} {r i:ℝ} (h:a.Site r i)
include h
theorem harbor:Lagoon.Port (a.arm r).model.W:=
  Lagoon.port_pull h.push h.good.frequency.ne' h.live.direct (h.good.harbor h.pos.1) (h.good.range 0).sector
theorem free:Cut.FreeWall (a.arm r).model ↔ a.clear:=by
  constructor
  · intro hv
    exact ⟨h.good,h.pos,Lagoon.clean_pull (Lagoon.inv_push h.push h.good.frequency.ne')
      (inv_pos.mpr h.good.frequency) (h.good.harbor h.pos.1) (a.mark 0).2.1 hv.1,h.sign.mp hv.2⟩
  intro hv
  exact ⟨Lagoon.clean_pull h.push h.good.frequency h.harbor (SecWeak.origin ..).2.1 hv.2.2.1,h.sign.mpr hv.2.2.2⟩
end Sheet.Site
end Chambers.Sct.Inlet
