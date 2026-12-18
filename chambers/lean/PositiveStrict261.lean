import PositiveCounter261
import PositiveDouble261

/-! If the other side has no equilibrium of negative trace, an
    upper source can carry only strictly attracting orbits. -/
open Set
noncomputable section
namespace Chambers.Fence
open FourCycles (ReturnAt Surrounds)
open Chambers.Offset (Raw)
open Chambers.Tests (chart)
variable {p : Raw} {m : Plane}

theorem Oval.pos_strict (h : Oval p) (hb : 0<p.B) (he : vel p.make m=0) (hy : 0<m.2)
    (hn : ∀ n, vel p.make n=0 → n.2<0 → 0≤tr p.make n) : Strict (field p.make) m := by
  have hx : 0<p.N := mul_pos (mul_pos hb (by linarith only [h.lo])) h.offset
  obtain ⟨w⟩ := Tests.roots hx
  have ho : 0 < w.change.scale := inv_pos.mpr (mul_pos hb w.hs)
  have ht : ContDiff ℝ 3 w.change.map := by
    change ContDiff ℝ 3 (fun z : Plane => w.matrix.apply z + 0)
    unfold FourCycles.Perko.Mat.apply;fun_prop
  have hv : w.params.saddleRange := w.params.saddleRange_of_positive (div_pos w.hr w.hs) h.lo h.hi
  have hq : 0 < w.params.k := sub_pos.mpr h.hi
  have hc : 1+4*w.params.k*w.params.C < 0 := by
    change 1+4*(1-p.q)*(p.C/p.B^2)<0
    rw [show 1+4*(1-p.q)*(p.C/p.B^2) = (p.B^2+4*(1-p.q)*p.C)/p.B^2 by field_simp]
    exact div_neg_of_neg_of_pos h.gap (sq_pos_of_pos hb)
  have hu (n : Plane) (he : w.params.field.eval n=0) (hy : n.2<0) :
      0≤w.params.field.trace n := by
    obtain ⟨z,rfl⟩ := w.change.map.surjective n
    have he' := w.change.symm.equilibrium he
    change (chart p).field.eval (w.change.map.symm (w.change.map z))=0 at he'
    rw [Homeomorph.symm_apply_apply,←Tests.spec,field_eval] at he'
    rw [w.ordinate] at hy
    have hl : z.2<0 := by simpa using (div_lt_iff₀ w.hs).mp hy
    rw [Tests.Roots.scalar]
    apply mul_nonneg ho.le
    rw [←Tests.spec,field_trace]
    exact hn z he' hl
  rw [←field_eval,Tests.spec] at he
  rw [Tests.spec]
  apply Strict.pull w.change ho ht
  intro G hG P x hP
  have hs := (Tests.sides hv (w.change.equilibrium he) (Tests.Roots.mot w hy) hP.1 hG).1
  exact ChamberInputs.Counter.contracts hv h.lo hq hc hu hs hP

theorem Oval.strict (h : Oval p) (hb : p.B≠0) (he : vel p.make m=0) (hy : 0<m.2)
    (ht : 0<tr p.make m) (hn : ∀ n, vel p.make n=0 → n.2<0 → 0≤tr p.make n) :
    Strict (field p.make) m := by
  rcases lt_or_gt_of_ne hb with hb|hb
  · exact h.neg_strict hb he hy ht
  exact h.pos_strict hb he hy hn

open FourCycles in
theorem Strict.subsingle {c : FourCycles.Perko.Chart} (h : Strict c.field m) (hm : 0<m.2) :
    (c.field.nest m).Subsingleton := by
  intro Γ hΓ Λ hΛ
  by_contra! hne
  obtain ⟨A⟩ := nest_annulus c.hor_T hΓ hΛ hne
  have he := hΓ.2.1
  let P := rayReturn c.field m
  let d := fun x : ℝ => x - P x
  have ha : P A.a = A.a := A.endpoint ⟨le_rfl,A.ab.le⟩ A.left
  have hb : P A.b = A.b := A.endpoint ⟨A.ab.le,le_rfl⟩ A.right
  have hd (x : ℝ) (hx : x ∈ Icc A.a A.b) : HasDerivAt d (1-deriv P x) x :=
    (hasDerivAt_id' x).sub ((A.regular he hx).1.differentiableAt.hasDerivAt)
  have hcross (x : ℝ) (hx : x ∈ Icc A.a A.b) (hh : d x=0) : 0 < deriv d x := by
    have hf : P x=x := (sub_eq_zero.mp hh).symm
    obtain ⟨L,⟨t,ht⟩,_,_⟩ := A.fixed_loop he hx hf
    have hG : c.field.PeriodicOrbit (range L.z) := ⟨L.z,L.ode,L.moves,⟨L.T,L.pos,L.per⟩,rfl⟩
    have hs : Surrounds (range L.z) m := by
      apply Perko.Chart.frame.projected_enclosed c.hor_T L he
      exact ⟨t,by simp [ht,launch]⟩
    have hx' := A.pos.trans_le hx.1
    have hr := Perko.Chart.ray_at he hm hx' hG ⟨t,ht⟩ (Perko.Chart.selfHit he hx' hG hs ⟨t,ht⟩)
    rw [(hd x hx).deriv]
    exact sub_pos.mpr (h _ hs _ _ hr)
  have H := Excursion.upcross (f:=d) A.ab (fun x hx => (hd x hx).differentiableAt)
    hcross (by simp [d,ha])
  simp [d,hb] at H

end Chambers.Fence
