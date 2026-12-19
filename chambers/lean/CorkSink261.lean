import CorkRoots261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable {a:Sheet}
namespace Oars
variable (o:Oars a t)
include o
theorem low (h:a.Side) (ha:o.A<2):OpenShallow (a.F t):=by
  obtain ⟨w,hw⟩:=o.rootdata
  apply (h.good.range t).shallow_of (by rw [a.pr];exact o.B) w
  rw [hw]
  rcases lt_or_ge (1/3:ℝ) a.q with hq|hq
  · exact .inr (.inl hq)
  left
  change o.A/(1+o.A)<2*(1+(1-a.q))/5
  have hk:o.A/(1+o.A)<2/3:=(div_lt_iff₀ (add_pos one_pos o.ap)).mpr (by linarith only [ha])
  linarith only [hk,hq]
theorem short (h:a.Side) (ha:o.A<a.P):OpenShallow (a.F t):=by
  rcases lt_or_ge (1/3:ℝ) a.q with hq|hq
  · obtain ⟨w,hw⟩:=o.rootdata
    apply (h.good.range t).shallow_of (by rw [a.pr];exact o.B) w
    rw [hw];exact .inr (.inl hq)
  exact o.low h (ha.trans (by unfold P;linarith only [hq]))
theorem margin (h:a.Side) (ha:0<(a.u+o.Y)*(a.v+o.Y)):0<Laguna.beta (a.F t):=by
  rw [o.β]
  have hr:=o.residue
  have ht:0<a.prod (-o.Y):=by
    rw [show a.prod (-o.Y)=(1+o.Y)*((a.u+o.Y)*(a.v+o.Y))*(a.w+o.Y) by unfold Sheet.prod;ring]
    exact mul_pos (mul_pos (add_pos one_pos o.yp) ha) (add_pos h.split.2.1 o.yp)
  exact pos_of_mul_pos_left (pos_of_mul_pos_left (pos_of_mul_pos_left (hr.symm ▸ mul_pos h.good.1.1 ht)
    (sq_nonneg _)) (sq_nonneg _)) (add_pos one_pos o.ap).le
end Oars
namespace Side
variable (h:a.Side)
include h
theorem bottom (he:0<a.atTrace a.u t):0<a.B+t:=by
  have h₁:0<a.P*(1-a.u)-a.B:=by
    unfold P B
    linarith only [h.un,mul_pos h.good.1.1 (show 0<1+a.v-a.u+a.w by linarith only [h.good.sorted.1,h.split.2.1])]
  change 0<(1-a.u)*(a.P*a.u+a.B)+t at he
  linarith only [he,mul_neg_of_neg_of_pos h.un h₁]
theorem sink_bounds (he:0<a.atTrace a.u t):OpenShallow (a.F t) ∧ 0<Laguna.beta (a.F t):=by
  obtain ⟨o⟩:=h.oars (h.bottom he)
  rw [o.rate] at he
  have hh:0<a.u+o.Y:=pos_of_mul_pos_right he (mul_pos o.p (sub_pos.mpr (h.un.trans o.xp))).le
  have hv:0<a.v+o.Y:=by linarith only [hh,h.good.sorted.1]
  refine ⟨o.short h ?_,o.margin h (mul_pos hh hv)⟩
  rw [Oars.A,div_lt_iff₀ o.xp]
  have hz:=o.sum
  unfold P B at hz
  unfold P
  linarith only [hz,mul_pos h.good.1.1 (show 0<1+a.w+(a.u+o.Y)+(a.v+o.Y) by linarith only [hh,hv,h.split.2.1])]
theorem north (hv:0≤a.P*a.v+a.B):0<a.sign:=by
  have hh:1<1/(1-a.w):=(lt_div_iff₀ (sub_pos.mpr h.split.2.2)).mpr (by linarith only [h.split.2.1])
  have hp:1/(1-a.v)<a.V+a.q:=by
    unfold V;linarith only [hh,h.good.1.1,one_div_pos.mpr (sub_pos.mpr (h.un.trans one_pos))]
  have hz:0<a.Z:=add_pos h.good.leading h.bp
  have hi:a.P≤a.Z*(1/(1-a.v)):=by
    rw [mul_one_div,le_div_iff₀ (sub_pos.mpr (h.split.1.trans one_pos))]
    unfold Z;linarith only [hv]
  exact sub_pos.mpr (hi.trans_lt (mul_lt_mul_of_pos_left hp hz))
theorem sink_sign (he:0<a.atTrace a.u 0):0<a.sign:=by
  change 0<(1-a.u)*(a.P*a.u+a.B)+0 at he
  rw [add_zero] at he
  have hu:=pos_of_mul_pos_right he (sub_pos.mpr (h.un.trans one_pos)).le
  apply h.north
  linarith only [hu,mul_lt_mul_of_pos_left h.good.sorted.1 h.good.leading]
end Side
end Sheet
end Chambers.Sct.Inlet
