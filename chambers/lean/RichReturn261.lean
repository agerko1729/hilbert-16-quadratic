import RichImproves261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Rich.Axis
open Chambers.Affine
variable {u:ℝ→Plane} {q:Point}
theorem Improves.connect (h:Improves u) {p n:Plane} (hp:p.2=0) (hn:n.2=0)
    (h₁:Tendsto u atBot (𝓝 p)) (h₂:Tendsto u atTop (𝓝 n)) : False := by
  obtain ⟨E,hc,he,hm,t,ht⟩:=h
  have hl: Tendsto (E ∘ u) atBot (𝓝 0):=(he p hp) ▸ (hc.tendsto p).comp h₁
  have hu: Tendsto (E ∘ u) atTop (𝓝 0):=(he n hn) ▸ (hc.tendsto n).comp h₂
  have hz: E ∘ u=fun _=>0 := by
    funext x
    exact le_antisymm (ge_of_tendsto hu ((eventually_ge_atTop x).mono fun _ h=>hm h))
      (le_of_tendsto hl ((eventually_le_atBot x).mono fun _ h=>hm h))
  rw [hz,deriv_const] at ht;exact lt_irrefl _ ht
theorem Improves.periodic (h:Improves u) {T:ℝ} (hp:0<T) (he:Function.Periodic u T) : False := by
  obtain ⟨E,_,_,hm,t,ht⟩:=h
  have hh: IsLocalMax (E ∘ u) t := by
    filter_upwards [eventually_lt_nhds (lt_add_of_pos_right t hp)] with x hx
    exact (hm hx.le).trans_eq (congrArg E (he t))
  exact ht.ne' (hh.hasDerivAt_eq_zero (differentiableAt_of_deriv_ne_zero ht.ne').hasDerivAt)
theorem Point.on_axis (q:Point) {p:Plane} (hz:vel q.f p=0) : det q.f p<0 ↔ p.2=0 := by
  constructor
  · intro hn
    by_contra hy
    rw [q.rate] at hz
    have hx: p.1=0 := (mul_eq_zero.mp (congrArg Prod.snd hz)).resolve_right hy
    have hv:=congrArg Prod.fst hz
    simp [Point.law,hx,q.hc.ne] at hv
    have ht:det q.f p= -q.C*p.2*(2*p.2-1-q.o):=by simp [Point.f,det,hx];ring
    rw [ht] at hn
    rcases hv with h|h
    · have he:p.2=1:=by linarith
      rw [he] at hn
      nlinarith only [hn,mul_pos (neg_pos.mpr q.hc) (show 0<1-q.o by linarith only [q.ho])]
    have he:p.2=q.o:=by linarith
    rw [he] at hn
    linarith only [hn,mul_pos (neg_pos.mpr q.hc) (mul_pos_of_neg_of_neg q.ho (show q.o-1<0 by linarith only [q.ho]))]
  intro hy
  have ht:=congrArg Prod.fst hz
  rw [q.rate] at ht
  simp [Point.law,hy] at ht
  have hv:det q.f p= -q.p*p.1^2-q.C*q.o:=by
    simp [det,Point.f,hy]
    linarith only [ht]
  rw [hv]
  linarith only [mul_nonneg q.hp.le (sq_nonneg p.1),mul_pos_of_neg_of_neg q.hc q.ho]
theorem Point.no_orbit (q:Point) {z:ℝ→Space} {T:ℝ} (h:ClosedOrbit q.f z T) : False := by
  let u:= affine ∘ z
  have hm:Move q u (fun t=>(z t).2):=⟨fun t=>h.toTrajectory.affine_rate (h.interior t).ne',
    h.toTrajectory.cont.snd,h.interior,fun t=>h.toTrajectory.affine_moving (h.interior t).ne'⟩
  have hT:Function.Periodic u T:=fun t=>congrArg affine (h.periodic t)
  by_cases hv:∃t,(u t).2≠0
  · obtain ⟨t,ht⟩:=hv
    exact (hm.improves ht).periodic h.pos hT
  push Not at hv
  have hd(t:ℝ) : HasDerivAt (fun v=>(u v).1) ((z t).2*(vel q.f (u t)).1) t:=(hm.rate t).fst
  obtain ⟨t,_,ht⟩:=exists_deriv_eq_zero h.pos (hm.du.fst.continuousOn)
    (show (u 0).1=(u T).1 by simpa using congrArg Prod.fst (hT 0).symm)
  rw [(hd t).deriv] at ht
  exact hm.real t (Prod.ext ((mul_eq_zero.mp ht).resolve_left (h.interior t).ne') (by simp [q.rate,hv]))
end Chambers.Sct.Rich.Axis