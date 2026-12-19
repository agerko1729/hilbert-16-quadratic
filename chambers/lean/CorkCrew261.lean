import CorkLines261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet.Bowing
variable {a:Sheet} {r d:ℝ}
structure Crew (a:Sheet) (r:ℝ):Prop where
  side:a.Side
  hr:a.u<r
  skew:r≠m a
  ht:r<rad a
  focus:(rad a-r)^2<4*a.Δ
  regular:port a r 0∈U
  cycle:(sizes (port a r 0) 0).2=1
  warmth:0<tr (seek a r 0 0) (loc a)
  alone:¬Tests.At (seek a r 0 0) (loc a)
def endAt (a:Sheet) (r:ℝ):=(rad a-r)/(r-a.u)
namespace Crew
variable (h:Crew a r)
include h
theorem hp:0<endAt a r:=div_pos (sub_pos.mpr h.ht) (sub_pos.mpr h.hr)
theorem stop:(r-a.u)*endAt a r=rad a-r:=mul_div_cancel₀ _ (sub_pos.mpr h.hr).ne'
theorem balance (hd:d∈Icc 0 (endAt a r)):0≤rad a-r-(r-a.u)*d∧(rad a-r-(r-a.u)*d)^2<4*a.Δ:=by
  have hp:=sub_pos.mpr h.hr
  have he:0≤rad a-r-(r-a.u)*d:=by linarith only [h.stop,mul_le_mul_of_nonneg_left hd.2 hp.le]
  refine ⟨he,lt_of_le_of_lt ?_ h.focus⟩
  exact pow_le_pow_left₀ he (by linarith only [mul_nonneg hp.le hd.1]) 2
theorem trace (hd:d<endAt a r):0<tr (port a r d) 0:=by
  rw [port,reverse_tr,(center ..).2.2]
  change 0< -(r-rad a+(r-a.u)*d)
  linarith only [h.stop,mul_lt_mul_of_pos_left hd (sub_pos.mpr h.hr)]
theorem block (hd:d∈Icc 0 (endAt a r)):Lagoon.Block (seek a r d 0):=by
  have he:=center a r d 0
  have hf:Node.Focus (jac (seek a r d 0) 0):=by
    rw [Node.Focus,trace_jac,determinant_jac,he.2.1,he.2.2]
    change (r-rad a+(r-a.u)*d)^2<4*a.Δ
    linarith only [(h.balance hd).2]
  have ha:0≤(jac (seek a r d 0) 0).1.2:=by simp [jac,seek];linarith only [hd.1]
  exact ⟨⟨he.1,fun _ hn=>pos_of_mul_pos_right (hf.sign hn) ha⟩,
    h.side.good.pos.trans_eq he.2.1.symm,simple h.side hd.1,(infinity h.side d).1,(infinity h.side d).2⟩
theorem away (hd:0<d):Twin.Pair.Absent (seek a r d 0) (loc a):=by
  have hi (d:ℝ) (hd:0≤d):(zeros (seek a r d 0)).Finite:=
    Zeros.finite (leading_of_good_infinity (infinity h.side d).1) (simple h.side hd)
  exact stretches h.side h.hr h.skew le_rfl (by simpa using hd) h.warmth h.alone (hi _ hd.le) (hi _ le_rfl)
theorem far (hd:0<d) (p:Plane) (hp:p≠0) (hz:vel (port a r d) p=0) (hf:Node.Focus (jac (port a r d) p)):Twin.Pair.Absent (port a r d) p:=by
  rw [Node.Focus,trace_jac,determinant_jac] at hf
  have ha:0<det (port a r d) p:=by linarith only [hf,sq_nonneg (tr (port a r d) p)]
  rw [port,←flipY_twice p,Hold.reverse_area] at ha
  rw [port,←flipY_twice p,Hold.reverse_zero] at hz
  rcases station h.side hd.le hz with he|he|he
  · exact (hp (by rw [←flipY_twice p,he,flipY_zero])).elim
  · rw [←flipY_twice p,he];exact backwards (h.away hd)
  exact (he.not_ge ha.le).elim
theorem only (hd:0<d):Fence.Crowd.Only (port a r d) 0:=by
  intro p hp
  by_contra hn
  exact (h.far hd p hn hp.zero (by rw [Node.Focus,trace_jac,determinant_jac];exact Fence.Crowd.focal hp)).none hp
theorem heat (hd:0<d):0<tr (seek a r d 0) (loc a):=
  h.warmth.trans (value h.side h.hr le_rfl (by simpa using hd))
end Crew
end Sheet.Bowing
end Chambers.Sct.Inlet
