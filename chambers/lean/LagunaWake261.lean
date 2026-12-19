import LagunaSide261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
open Lagoon (Sec)
open Node.Elliptic (Trap)
variable {a:Sheet}
namespace Side
variable (h:a.Side)
include h
set_option maxHeartbeats 1400000 in
theorem margin:Laguna.beta (a.F 0)*a.B^2*a.P^3=a.q*(a.B+a.P*a.u)*(a.B+a.P*a.v)*(a.B+a.P*a.w):=by
  obtain ⟨e,he⟩:=a.rootdata h.good.leading h.bp
  have ht:=h.good.top h.2 (t:=0) le_rfl (by linarith only [h.good.pos])
  rw [Laguna.beta,back_data ht.B e,he]
  have hp:=h.good.leading
  have hb:=h.bp
  have hv:0<a.P+a.B:=add_pos hp hb
  simp only [FourCycles.Params.β,FourCycles.Params.R,FourCycles.Params.xNull,Sheet.data]
  rw [show 1+2*a.q=a.P from rfl]
  field_simp
  unfold B P C Δ;ring
theorem short (hs:a.sign≤0):a.u< -2:=by
  have he:=h.stair.lower h.good hs le_rfl h.good.1.1
  change ((1+2*0)+(1+2*0-0*(1+a.u+a.v+a.w)))*(a.V+0)-(1+2*0)<0 at he
  have hv:0<1-a.v:=sub_pos.mpr (h.2.1.trans one_pos)
  have hu:1/(1-a.u)≤1/(1-a.v):=one_div_le_one_div_of_le hv (by linarith only [h.good.sorted.1])
  have hw:1<1/(1-a.w):=(lt_div_iff₀ (sub_pos.mpr h.2.2.2)).mpr (by linarith only [h.2.2.1])
  have ht:1/(1-a.u)<(1:ℝ)/4:=by unfold V at he;linarith only [he,hw,hu]
  rw [div_lt_iff₀ (sub_pos.mpr (h.un.trans one_pos))] at ht
  linarith only [ht]
theorem anchor (hk:Trap (a.F 0)):a.P*a.v+a.B<0:=by
  have hu:a.u< -2:=by
    rcases le_or_gt a.sign 0 with hs|hs
    · exact h.short hs
    obtain ⟨hq,hb,_⟩:=h.good.demand hs hk
    by_contra! he
    have hh: -4< a.u+a.v+a.w:=by linarith only [he,h.good.2.1,h.2.2.1]
    unfold B at hb
    linarith only [hb,hq,mul_lt_mul_of_pos_left hh h.good.1.1]
  have hv:a.B+a.P*a.u<0:=by
    unfold B P
    linarith only [hu,h.good.1.2,mul_lt_mul_of_pos_left h.good.2.1 h.good.1.1,mul_pos h.good.1.1 h.2.2.1]
  have ht:=h.good.top h.2 (t:=0) le_rfl (by linarith only [h.good.pos])
  have ha:=ht.ample h.good.weak (a.mark 0).2.1 (hk.birth h.good.weak (h.good.hl _) (h.good.simple _) (h.good.hp _))
  have hp:0<Laguna.beta (a.F 0):=(ht.weak (a.mark 0).1 (a.mark 0).2.1).2.trans_le ha
  have hm:=h.margin
  have hg:0<a.q*(a.B+a.P*a.u)*(a.B+a.P*a.v):=by
    apply pos_of_mul_pos_left _ (add_pos h.bp (mul_pos h.good.leading h.2.2.1)).le
    rw [←hm];exact mul_pos (mul_pos hp (sq_pos_of_pos h.bp)) (pow_pos h.good.leading _)
  rw [add_comm]
  exact neg_of_mul_pos_right hg (mul_neg_of_pos_of_neg h.good.1.1 hv).le
theorem cold (hs:a.sign<0):Trap (a.F 0):=by
  obtain ⟨t,ht⟩:=h.good.weak_seen (h.good.attracts hs)
  exact h.good.trap_of_seen ht
theorem port (hs:a.sign<0):Lagoon.Port (a.F 0):=h.good.split_weak h.2 (h.cold hs)
theorem harbor (hs:a.sign<0):Lagoon.Port a.helm.model.W:=
  Lagoon.port_pull h.push h.good.frequency.ne' h.live.direct (h.port hs) (h.good.range _).sector
theorem free (hs:a.sign<0):Cut.FreeWall a.helm.model ↔ Hopf.Clean (a.F 0) 0:=by
  constructor
  · intro hv
    exact Lagoon.clean_pull (Lagoon.inv_push h.push h.good.frequency.ne')
      (inv_pos.mpr h.good.frequency) (h.port hs) (a.mark _).2.1 hv.1
  intro hv
  exact ⟨Lagoon.clean_pull h.push h.good.frequency (h.harbor hs) (SecWeak.origin ..).2.1 hv,h.sign.mpr hs⟩
end Side
end Sheet
end Chambers.Sct.Inlet
