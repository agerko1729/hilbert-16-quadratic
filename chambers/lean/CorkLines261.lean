import CorkFront261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet.Bowing
def poly (a:Sheet) (d y:ℝ):=m a*y^2+(m a+n a-1+(m a-a.u)*d)*y+n a*(1+d)
def der (a:Sheet) (d y:ℝ):=2*m a*y+m a+n a-1+(m a-a.u)*d
def tip (a:Sheet):= -n a/(m a-a.u)
variable {a:Sheet} {r d:ℝ}
theorem cut (h:a.Side):0<poly a d (tip a):=by
  have hp:=sub_pos.mpr (bound h).1
  have ht:tip a<0:=div_neg_of_neg_of_pos (neg_neg_of_pos (bound h).2.2) hp
  have he:tip a*(m a-a.u)= -n a:=div_mul_cancel₀ _ hp.ne'
  have hv:poly a d (tip a)=tip a*(a.u-1+a.u*tip a):=by unfold poly;linear_combination (1+d+tip a)*he
  rw [hv]
  apply mul_pos_of_neg_of_neg ht
  apply neg_of_mul_neg_left _ hp.le
  have hh:(a.u-1+a.u*tip a)*(m a-a.u)= -(a.v-a.u)*(a.w-a.u):=by
    unfold m n at *;linear_combination a.u*he
  rw [hh]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr h.good.sorted.1)) (sub_pos.mpr h.good.sorted.2.2)
theorem trace_line (h:a.Side) (hd:0≤d) (he:poly a d y=0):
    (n a+(m a-a.u)*y)*der a d y<0:=by
  have hc:y*der a d y<0:=by
    unfold poly at he;unfold der
    linarith only [he,mul_nonpos_of_nonpos_of_nonneg (bound h).2.1.le (sq_nonneg y),mul_pos (bound h).2.2 (add_pos_of_pos_of_nonneg one_pos hd)]
  have hr:=sub_pos.mpr (bound h).1
  rcases mul_neg_iff.mp hc with ⟨hy,hp⟩|⟨hy,hp⟩
  · exact mul_neg_of_pos_of_neg (add_pos (bound h).2.2 (mul_pos hr hy)) hp
  have hk:y<tip a:=by
    have hw:0<der a d y*(tip a-y):=by
      have ht:=cut (d:=d) h
      unfold poly at ht he;unfold der
      linarith only [he,ht,mul_nonpos_of_nonpos_of_nonneg (bound h).2.1.le (sq_nonneg (tip a-y))]
    exact sub_pos.mp (pos_of_mul_pos_right hw hp.le)
  have he:tip a*(m a-a.u)= -n a:=div_mul_cancel₀ _ hr.ne'
  exact mul_neg_of_neg_of_pos (by linarith only [he,mul_lt_mul_of_pos_right hk hr]) hp
theorem station (h:a.Side) (hd:0≤d) (hz:vel (seek a r d 0) p=0):p=0 ∨ p=loc a ∨ det (seek a r d 0) p<0:=by
  have hh:=axes a r d 0 p
  rw [hz,Prod.fst_zero,Prod.snd_zero,mul_zero,sub_zero] at hh
  rcases mul_eq_zero.mp hh.symm with ha|ha
  · exact (two _ _ _ h hz ((mul_eq_zero.mp ha).resolve_left h.good.1.1.ne')).imp_right Or.inl
  right;right
  have hx:p.1=m a*p.2+n a:=by unfold bar at ha;linarith only [ha]
  have hy:poly a d p.2=0:=by
    have he:=terms a r d 0 p
    simp only [hz,Prod.snd_zero,sc,zero_mul,add_zero,hx] at he
    unfold poly;linear_combination -he
  have he:det (seek a r d 0) p=a.q*((n a+(m a-a.u)*p.2)*der a d p.2):=by
    simp [seek,det,hx,der];ring
  rw [he];exact mul_neg_of_pos_of_neg h.good.1.1 (trace_line h hd hy)
theorem simple (h:a.Side) (hd:0≤d):SimpleZeros (seek a r d 0):=by
  intro p hp
  rcases station h hd hp with rfl|rfl|hh
  · rw [(center ..).2.1];exact h.good.pos.ne'
  · exact (live _ _ _ h).ne'
  exact hh.ne
theorem infinity (h:a.Side) (d:ℝ):¬badInfinity (seek a r d 0) ∧ leadingTag (seek a r d 0)=0:=by
  have he:r₀ a (r-rad a)=r:=by unfold rad r₀;ring
  have hh:seek a r 0 0=a.F (r-rad a):=by rw [←start,he]
  have hp (p:Plane):hom (seek a r d 0) p 0=hom (seek a r 0 0) p 0:=by simp [seek,hom]
  have hu (p:Plane):turn (seek a r d 0) p=turn (seek a r 0 0) p:=by simp [seek,turn]
  have hv:badInfinity (seek a r d 0)↔badInfinity (seek a r 0 0):=by simp only [badInfinity,ang,hp,hu]
  have hl:leadingTag (seek a r d 0)=leadingTag (seek a r 0 0):=by simp [leadingTag,seek]
  have hi:=(h.good.range (r-rad a)).sector.infty
  rw [hv,hl,hh];exact ⟨hi.1,hi.2.2⟩
end Sheet.Bowing
end Chambers.Sct.Inlet
