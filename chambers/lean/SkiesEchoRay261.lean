import SkiesWaveLinked261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast
open Chambers.Affine Wheel Trine
open FourCycles (rayReturn launch)
open FourCycles.Confinement (Signed ZeroTrace LyapOrder HasRay freq)
open FourCycles.Focus.General (mode D4 order F4)
open FourCycles.Perko.Chart
variable {f:Coeff} {m:Plane} {w:Data} {p:Ray.Model} {a x c:ℝ}
theorem side_gap (hz:vel f m=0) (h:ZeroTrace (field f) m) (hh:Hopf.first f m≠0):
    ∀ᶠ r in 𝓝[>] (0:ℝ),0<(rayReturn (field f) m r-r)*Hopf.first f m:=by
  let A:=mode (field f) m
  have hn':D4 A≠0:=right_ne_zero_of_mul hh
  let P:LyapOrder (field f) m 2:=order h (F4 A) hn'
  let k:=freq (field f) m / freq (field f) m ^ 2 / 8
  have hk:0<k:=by have:=h.wpos;unfold k;positivity
  have he:P.c=k*Hopf.first f m:=by
    change _ / _ ^ 2 * D4 A = k*(8*D4 A)
    unfold k;ring
  obtain ⟨H⟩:=h.sectionFlow
  let u:=fun x:ℝ=>((FourCycles.Flow.coefficients (field f),m),x)
  have ht:Continuous u:=by unfold u;fun_prop
  have hd:=((ht.tendsto 0).eventually (Signed.physical H)).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))
  filter_upwards [FourCycles.Confinement.Hopf.outer_sign P h H,hd,self_mem_nhdsWithin] with r hv hd hp
  simp only [u,FourCycles.Flow.field_coefficients] at hd
  rw [he,mul_left_comm] at hv
  rw [hd hp ((field_eval _ _).trans hz),mul_assoc]
  exact mul_pos hp (pos_of_mul_pos_right hv hk.le)
theorem earlier (h:Ray.Cross p.field m x) (he:p.field.eval m=0) (hm:0<m.2)
    (ha:0<a) (hh:a<x) (hg:0<(rayReturn p.field m a-a)*c):
    ∀ᶠ t in 𝓝 (0:ℝ),t*c<0→∃y∈Ioo a x,Ray.Cross (p.tipped t).field m y:=by
  obtain ⟨G,hG,hs,hP⟩:=h.realize he hm
  have hv:launch m x∈G:=(show launch m x∈G∩FourCycles.markRay m from hG.symm ▸ mem_singleton _).1
  have hi:=FourCycles.Confinement.disk_return hP.1 hs he p.hor_T h.1.pos hv
  have hreg (y:ℝ) (hy:y∈Icc a x):HasRay (p.tipped 0).field m y:=by rw [tipped_zero];exact hi _ ⟨ha.trans_le hy.1,hy.2⟩
  have hnear:∀ᶠ t in 𝓝 (0:ℝ),∀y∈Icc a x,HasRay (p.tipped t).field m y:=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    exact fun y hy=>(tipped_regular_ray he (hreg _ hy)).2
  let F:=fun t y=>p.tippedGap m (t,y)
  have hc:ContinuousAt (fun t=>F t a*c) 0:=
    ((tipped_regular_ray he (hreg _ ⟨le_rfl,hh.le⟩)).1.continuousAt.comp (f:=fun t=>(t,a))
      (continuousAt_id.prodMk continuousAt_const)).mul continuousAt_const
  have hc':0<F 0 a*c:=by simpa [F,tippedGap] using hg
  have hx:=hreg x ⟨hh.le,le_rfl⟩
  have hi:=hx.hit
  have heq:rayReturn (p.tipped 0).field m x=x:=by rw [tipped_zero];exact h.2
  rw [heq] at hi
  have sg:=Wheel.rising_sign (tipped_increases he hm hx.pos hi) (sub_eq_zero.mpr heq)
  filter_upwards [hnear,hc.eventually_const_lt hc',eventually_nhdsWithin_iff.mp sg.1,
    eventually_nhdsWithin_iff.mp sg.2] with t hr hv hu hd ht
  apply Ray.between ((p.tipped_stationary t m).mpr he) hr hh
  rcases mul_neg_iff.mp ht with ht|ht
  · exact mul_neg_of_neg_of_pos (neg_of_mul_pos_left hv ht.2.le) (hu ht.1)
  exact mul_neg_of_pos_of_neg (pos_of_mul_pos_left hv ht.2.le) (hd ht.1)
end Chambers.Skies.Median.Coast