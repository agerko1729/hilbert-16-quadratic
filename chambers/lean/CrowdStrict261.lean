import CrowdStrong261

/-! Strict contraction for every strong return in a
single-direction chart with more than two finite zeros
and with opposite-sign damping roots. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Offset (Raw)
open Tests (chart)
open FourCycles (Params)
open Two (Bay asRaw model)
variable {p : Raw} {m : Plane} {f : Coeff}

def Full (f : Coeff) := ∀m n,¬(∀z,vel f z=0 → z=m ∨ z=n)
theorem full_of_three {u v w : Plane} (hu : vel f u=0) (hv : vel f v=0) (hw : vel f w=0)
    (ha : u≠v) (hb : u≠w) (hc : v≠w) : Full f := by
  intro m n h
  grind
theorem Full.opp (h : Full p.make) : Full (opp p).make := by
  intro m n he
  apply h (-m) (-n)
  intro z hz
  rcases he (-z) (by rwa [opp_vel]) with h|h
  · exact .inl (neg_eq_iff_eq_neg.mp h)
  exact .inr (neg_eq_iff_eq_neg.mp h)
theorem Full.model (h : Full p.make) (w : (chart p).Roots) : Full (Two.model w.params) := by
  intro m n he
  apply h (w.change.map.symm m) (w.change.map.symm n)
  intro z hz
  have hv := w.change.equilibrium (a:=z) (by rw [←Tests.spec,field_eval];exact hz)
  rcases he _ ((Ascend.evalu _ _).symm.trans hv) with e|e
  · exact .inl (by rw [←e,Homeomorph.symm_apply_apply])
  exact .inr (by rw [←e,Homeomorph.symm_apply_apply])
theorem bay (h : Oval p) (hb : 0<p.B) (w : (chart p).Roots) : Bay w.params := by
  refine ⟨h.lo,sub_pos.mpr h.hi,div_pos w.hr w.hs,?_⟩
  change 1+4*(1-p.q)*(p.C/p.B^2)<0
  rw [show 1+4*(1-p.q)*(p.C/p.B^2) = (p.B^2+4*(1-p.q)*p.C)/p.B^2 by field_simp]
  exact div_neg_of_neg_of_pos h.gap (sq_pos_of_pos hb)
theorem normalize_strict {p : Params} (h : Bay p) (ha : Full (model p))
    (he : p.field.eval m=0) (hy : 0<m.2) (ht : p.field.trace m≠0) : Strict p.field m := by
  intro G hs P x hv
  by_contra! hn
  obtain ⟨n,he⟩ := single h he hy ht hs hv hn
  exact ha m n he.list

theorem strict (h : Oval p) (hb : 0<p.B) (hu : Full p.make) (he : vel p.make m=0)
    (hy : 0<m.2) (ht : tr p.make m≠0) : Strict (field p.make) m := by
  have hx : 0<p.N := mul_pos (mul_pos hb (by linarith only [h.lo])) h.offset
  obtain ⟨w⟩ := Tests.roots hx
  have ho : 0<w.change.scale := inv_pos.mpr (mul_pos hb w.hs)
  have hs : ContDiff ℝ 3 w.change.map := by
    change ContDiff ℝ 3 (fun z : Plane => w.matrix.apply z + 0)
    unfold FourCycles.Perko.Mat.apply;fun_prop
  rw [←field_eval,Tests.spec] at he
  rw [←field_trace,Tests.spec] at ht
  rw [Tests.spec]
  exact Strict.pull w.change ho hs (normalize_strict (bay h hb w) (hu.model w) (w.change.equilibrium he)
    (Tests.Roots.mot w hy) (by rw [Tests.Roots.scalar];exact mul_ne_zero ho.ne' ht))

theorem absent (h : Oval p) (hb : 0<p.B) (hu : Full p.make)
    (he : vel p.make m=0) (hy : 0<m.2) (ht : tr p.make m<0) : ¬Carries p m := by
  have hs := strict h hb hu he hy ht.ne
  rw [Tests.spec] at hs
  exact hs.sink_absent hy (by rw [←Tests.spec,field_eval];exact he) (by rw [←Tests.spec,field_trace];exact ht)

end Chambers.Fence.Crowd