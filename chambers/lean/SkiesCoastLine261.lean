import SkiesCoastRepel261
import AscendLine261
open Set
noncomputable section
namespace Chambers.Skies.Median.Coast
open Chambers.Affine Trine Chart Wheel
variable {w:Data} (h:w.Roots)
include h
theorem horizontal (p:Pole w) (hs:p.σ=1) (he:(hi w).δ=0):
    p.g=0 ∧ 0<p.center.2:=by
  have hj:=p.join h;rw [hs,one_mul] at hj
  have hk:=mul_pos h.posA h.posB
  have hv:=poly_B w
  rw [p.factor,he,mul_zero] at hv
  have hp:w.A*w.B=p.z:=sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_right
    (add_pos (mul_pos (sub_pos.mpr h.k) hk) hj).ne')
  have hx:p.X w.A<p.X w.B:=by
    apply sub_neg.mp;apply neg_of_mul_neg_left _ hk.le
    rw [p.diffX h.posA.ne' h.posB.ne']
    exact mul_neg_of_neg_of_pos (sub_neg.mpr h.hA) (add_pos (mul_pos (mul_pos h.posK h.posA) h.posB) hj)
  have hy:p.Y w.A=p.Y w.B:=by
    have ht:=p.diffY h.posA.ne' h.posB.ne'
    rw [←hp,sub_self,mul_zero] at ht
    exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right hk.ne')
  obtain ⟨_,hb,ha,_⟩:=p.equal_all h
  rw [←hy] at hb
  have hz:p.Y w.A=0:=(mul_eq_zero.mp (show (p.X w.B-p.X w.A)*p.Y w.A=0 by linarith only [hb,ha])).resolve_left (sub_pos.mpr hx).ne'
  have hm:p.Y w.A<p.Y w.C:=by
    apply sub_neg.mp;apply neg_of_mul_neg_left _ (mul_pos h.posA h.hC).le
    rw [p.diffY h.posA.ne' h.hC.ne',hs,one_mul,←hp]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr (h.hB.trans h.hA)) (sub_pos.mpr (mul_lt_mul_of_pos_left h.hB h.posA))
  rw [hz,mul_zero,eq_comm,neg_eq_zero] at ha
  rw [Pole.center,w.zenith];exact ⟨ha,hz.symm.trans_lt hm⟩
theorem straight (ht:0<tr w.f w.q) (he:(hi w).δ=0):Fence.Strict (field w.f) w.q:=by
  obtain ⟨p,hp⟩:=choice h 1 (.inl rfl)
  obtain ⟨ha,hb⟩:=horizontal h p hp he
  have hg:=p.signB h;rw [hp,one_mul] at hg
  have hi:ContDiff ℝ 3 (p.frame h).conjugacy.map:=by
    change ContDiff ℝ 3 (fun z=>act p.M z+p.off)
    unfold act;fun_prop
  apply Fence.Strict.pull (p.frame h).conjugacy zero_lt_one hi
  change Fence.Strict (field p.raw.make) p.center
  rw [Tests.spec]
  have hv:(Tests.chart p.raw).field.eval p.center=0:=by
    rw [←Tests.spec,field_eval];exact (frame_zeros (p.frame h) w.q).mpr h.zn.2.1
  have hj:0<(Tests.chart p.raw).field.trace p.center:=by
    rw [←Tests.spec,field_trace];exact ht.trans_eq ((p.frame h).eigenvalues _).1.symm
  exact fun G hs P x hr=>ChamberLine.strong_source (c:=Tests.chart p.raw) ha hg (p.tpos h) (p.small h) hb hj hv hs hr
theorem close_source (ht:0<tr w.f w.q) (hu:test w≤0) (hs:0≤tr w.f w.s) (hm:w.m<0):
    Fence.Strict (field w.f) w.q:=by
  intro G hs' P x hP
  have hc:Binest.Circle w.f w.q G:=⟨hP.1,hs',h.zn.2.1⟩
  have hf:=hc.focus;rw [Node.Focus,trace_jac,determinant_jac] at hf
  obtain ⟨p,hp,he⟩:=low h hf (lower_test h hc hu)
  exact he.strict hp hm ht hs _ hs' _ _ hP
theorem apart (ht:0<tr w.f w.q) (hu:test w≤0) (he:(hi w).δ≤0):Fence.Strict (field w.f) w.q:=by
  rcases he.eq_or_lt with he|he
  · exact straight h ht he
  rcases le_or_gt 0 w.m with hm|hm
  · exact contracts_side h ht.le (.inr hm) he
  rcases le_total (tr w.f w.s) 0 with hv|hv
  · exact contracts_side h ht.le (.inl hv) he
  exact close_source h ht hu hv hm
end Chambers.Skies.Median.Coast