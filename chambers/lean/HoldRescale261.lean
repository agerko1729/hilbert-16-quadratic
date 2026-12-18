import HoldFrame261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold
open Chambers.Affine Twin
variable {a:Pair} {v:Flank.Well} {f:Coeff} {c d:ℝ}
def linked (a:Pair) (f:Coeff) := ∃(A:Matrix2)(u:Plane)(c:ℝ),
  0<c ∧ 0<determinant A ∧ act A (1,0)+u=0 ∧ Pushes A u (c • a.form (-a.β)) f
theorem link_from (w:Rich.Vessel v) (h:v.Prime) (hc:0<c) (hd:0<d) (he:v.link=a.swing.stretch c d):
    linked a (reverse w.P.W):=by
  let z:=w.k*c
  let B:=Pair.diag d
  let A:=compose mirror2 (compose w.axes (compose B mirror2))
  let u:=act mirror2 w.origin
  have hb:determinant B=d:=by simp [B,Pair.diag,determinant,wedge]
  have hm:determinant mirror2= -1:=by norm_num [mirror2,determinant,wedge]
  have ha:0<determinant A:=by
    unfold A;rw [det_comp,det_comp,det_comp,hb,hm];nlinarith only [mul_pos (w.direct h) hd]
  have ha':act A (1,0)+u=0:=by
    have hv:act B (act mirror2 (1,0))=(1,0):=by simp [act,B,Pair.diag,mirror2]
    unfold A u
    rw [act_comp,act_comp,act_comp,hv,←act_add,w.base h,act_zero]
  refine ⟨A,u,z,mul_pos w.clock hc,ha,ha',?_⟩
  have hx:=TraceWall.frame_scale (a.swing_push (-a.β)) c
  rw [neg_neg] at hx
  have hv:=Pair.stretch_frame hd.ne' a.swing c a.β
  have hz:c*a.β= -v.link.β:=by rw [he];simp [Pair.stretch,Pair.swing]
  rw [←he,hz] at hv
  have hu:Pushes (compose w.axes (compose B mirror2)) w.origin (c • -a.form (-a.β)) (w.k⁻¹ • w.P.W):=by
    simpa only [act_zero,zero_add] using ((hx.comp hv).comp (w.link h))
  have hq:=negate_push (TraceWall.frame_scale hu w.k)
  rw [smul_inv_smul₀ w.clock.ne',smul_smul,smul_neg,neg_neg] at hq
  simpa only [A,u,z,reverse,add_zero] using hq.comp (mirror_push (-w.P.W))
theorem linked.held (h:linked a f) (hg:Wheel.Held (a.atMark 1 (-a.β))):Wheel.Held f:=by
  obtain ⟨A,u,c,hc,_,hz,hm⟩:=h
  have hi:(1:ℝ)^2=1:=by norm_num
  have ht:=TraceWall.frame_scale (a.frame hi (-a.β)).inverse c
  have hv: -act (inv (Pair.reflect 1)) (-1,0)=(1,0):=by
    ext <;>norm_num [act,inv,adj,determinant,wedge,Pair.reflect]
  rw [hv] at ht
  have he:=ht.comp hm
  rw [hz] at he
  exact (hg.scale hc).push he
end Chambers.Sct.Hold