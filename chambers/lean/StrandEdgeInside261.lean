import StrandEdgeWall261

/-! Bounds on the incoming separatrix using
    the graph barrier in reverse time. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Fade
open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
open ChamberWeakWall (Wall)
variable {p:Params} {z:Space}
namespace Edge
variable {d u r l N B T Y q C A:ℝ}
open Wire
variable {m:Plane} {j b t:ℝ}
section
variable (s:Rail v m j b)
theorem above (ht:t≤0):b≤s.y t:=s.initial.symm.trans_le (s.anti.antitoneOn ht (show (0:ℝ)≤0 from le_rfl) ht)
theorem velocity (ht:t≤0):HasDerivAt s.z (j • (decode v).field.eval (s.z t)) t:=by
  simpa only [scaled] using s.ode t ht
theorem descends (ht:t≤0): j*speed (decode v) (s.z t)≤0:=by
  have hp:=s.pos.trans_le (above s ht)
  have hh:(vel (j • F v) (s.z t)).2≤0:=ht.eq_or_lt.elim (fun e=>by rw [e,s.still]) (fun h=>(s.down _ h).le)
  rw [scaled] at hh
  change j*((decode v).field.eval (s.z t)).2≤0 at hh
  rw [vertical (w:=s.z t) hp.ne'] at hh
  exact nonpos_of_mul_nonpos_left (by rw [mul_right_comm,mul_assoc];exact hh) hp

end
namespace Stock
variable (h:Stock (decode v) B d u r N T Y) (hw:Well (decode v)) (hc:Crest v m) (s:Rail v m (-1) b)
include h hw hc s
theorem inside (ht:t≤0) (hy:Y≤s.y t) (hh:s.y t<T):0<border (decode v) B r T (s.z t):=by
  obtain ⟨a,ha,hA⟩:=s.crosses ht hh (h.taller (hc.pos hw) (hc.rises hw))
  have ha' :=ha.le.trans ht
  let P(x:ℝ):= -border (decode v) B r T (s.z x)
  have hi:P a≤0:=neg_nonpos.mpr (h.begin hA (by linarith only [descends s ha'])).le
  have ho (x:ℝ) (hx:x∈Icc a t):Y≤s.y x ∧ s.y x≤T:=
    ⟨hy.trans (s.anti.antitoneOn (hx.2.trans ht) ht hx.2),
    (s.anti.antitoneOn ha' (hx.2.trans ht) hx.1).trans_eq hA⟩
  have hd (x:ℝ) (hx:x∈Icc a t):HasDerivAt P (flow (decode v) B r T (s.z x)) x:=by
    have hg:=velocity s (hx.2.trans ht)
    rw [neg_one_smul] at hg
    have hj:HasDerivAt (fun i:ℝ=>(s.z i).1) _ x:=hg.fst
    refine (hj.fun_sub ((slope (p:=decode v) (B:=B) (r:=r) (T:=T)
      (h.rules.low.trans_le (ho x hx).1)).comp x hg.snd)).neg.congr_deriv ?_
    simp only [flow,Prod.fst_neg,Prod.snd_neg,Rail.y]
    ring
  have he:P t<0:=Barriers.fence hd hi (fun x hx he=>h.down (ho x hx).1 (ho x hx).2 (neg_eq_zero.mp he))
    t ⟨ha,le_rfl⟩
  exact neg_neg_iff_pos.mp he

theorem shallow:b<Y:=by
  by_contra! hh
  have hy:=hh.trans_eq s.initial.symm
  have ht:s.y 0<T:=by rw [s.initial];linarith only [s.small,h.top,h.np,h.rules.high]
  have he:=h.lead hy (h.inside hw hc s le_rfl hy ht).le
  have hp:s.y 0<K r T Y:=by rw [s.initial];exact (s.small.trans h.top).trans h.rules.force.2
  have hv:=s.still
  rw [scaled,neg_one_smul,Prod.snd_neg,neg_eq_zero,vertical (w:=s.z 0) (s.pos.trans_eq s.initial.symm).ne'] at hv
  exact (mul_pos (s.pos.trans_eq s.initial.symm) ((mul_pos h.factor (sub_pos.mpr hp)).trans_le he)).ne' hv

theorem fast (ht:t≤0) (hy:Y≤s.y t) (hh:s.y t≤2*Y):B*K r T Y/2≤speed (decode v) (s.z t):=by
  have hd:s.y t<T:=by linarith only [hh,h.rules.long,h.rules.small]
  have he:=h.lead hy (h.inside hw hc s ht hy hd).le
  have ha:K r T Y/2≤K r T Y-s.y t:=by linarith only [hh,h.rules.small,h.rules.force.1,h.rules.force.2]
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left ha h.factor.le).trans he
end Stock
end Edge
end Chambers.Sct.Jump.Fade
