import AscendBasinParcel261
/-! A speed bound for two legs of a periodic orbit. Positive trace at
each possible stationary limit compensates for loss of speed there. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Trident
open FourCycles Saddle
open ChamberFlightPeriod (offset potential power)
open ChamberFlightRadius (euclid)
variable {p:Params} {L:Loop p.field} {D K B:ℝ}
theorem deadline (d:TwoArcs p L) (hp:p.saddleRange)
    (hd:(d.paired hp).e.duration≤(d.paired hp).i.duration) (hk:0≤K) (hb:0≤B)
    (hoff:∀ z∈range L.z, |offset p z| ≤B ∧ z.2≤B)
    (h:∀ z∈range L.z,D≤K*euclid (p.field.eval z)^2+p.field.trace z):
    D*(d.c-d.a)≤2*K*B^2:=by
  let f (t:ℝ):=p.field.trace (L.z t)
  have hc:Continuous f:=by
    have hc':Continuous L.z:=continuous_iff_continuousAt.mpr (fun t=>(L.ode t).continuousAt)
    unfold f FourCycles.Field.trace Poly.dx Poly.dy;fun_prop
  let H (v t:ℝ):=K*(potential p (L.z t)+v*(L.z t).2)+(∫ u in d.a..t,f u)-D*t
  have rate (v t:ℝ):HasDerivAt (H v)
      (K*(euclid (p.field.eval (L.z t))^2+(v-offset p (L.z t))*(p.field.eval (L.z t)).2)+f t-D) t:=by
    have hi:=intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable d.a t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    have hy:HasDerivAt (fun u=>(L.z u).2) (p.field.eval (L.z t)).2 t:=(L.ode t).snd
    apply (((((power L t).fun_add (hy.const_mul v)).const_mul K).fun_add hi).fun_sub
      ((hasDerivAt_id' t).const_mul D)).congr_deriv
    ring
  have bound (v a b:ℝ) (hl:a≤b)
      (hj:∀ t∈Ioo a b, 0≤(v-offset p (L.z t))*(p.field.eval (L.z t)).2):H v a≤H v b:=by
    have hmono:MonotoneOn (H v) (Icc a b):=by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
        (fun t _=>(rate v t).continuousAt.continuousWithinAt) (fun t _=>(rate v t).differentiableAt.differentiableWithinAt)
      rw [interior_Icc]
      intro t ht
      rw [(rate v t).deriv]
      unfold f
      linarith only [mul_nonneg hk (hj t ht),h _ (mem_range_self t)]
    exact hmono ⟨le_rfl,hl⟩ ⟨hl,le_rfl⟩ hl
  have u:=bound B d.a d.b d.ab.le (fun t ht=>mul_nonneg
    (sub_nonneg.mpr (abs_le.mp (hoff _ (mem_range_self t)).1).2) (d.rising t ht).le)
  have v:=bound (-B) d.b d.c d.bc.le (fun t ht=>mul_nonneg_of_nonpos_of_nonpos
    (sub_nonpos.mpr (abs_le.mp (hoff _ (mem_range_self t)).1).1) (d.falling t ht).le)
  have hh:(∫ t in d.a..d.c,f t)≤0:=(d.paired_duration hp).symm.trans_le (sub_nonpos.mpr hd)
  unfold H at u v
  rw [intervalIntegral.integral_same] at u
  rw [d.closed] at v
  linarith only [u,v,hh,mul_nonneg (mul_nonneg hk hb) (d.pos d.a).le,
    mul_le_mul_of_nonneg_left (hoff _ (mem_range_self d.b)).2 (mul_nonneg hk hb)]
end Chambers.Trident