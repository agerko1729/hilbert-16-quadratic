import SkiesCoastTame261
import SkiesCoastWeight261
open Set
noncomputable section
namespace Chambers.Skies.Median.Coast
open Chambers.Affine Trine Chart Wheel
open Limit.SaddleProduct (Weight)
variable {w:Data} (h:w.Roots)
def force (w:Data) (s:ℝ):Weight:=⟨s,s*(3-2*w.k)⟩
include h
theorem pivot' (ht:tr w.f w.q^2≤4*det w.f w.q) (N:Network w.f):N.Pivot w.q:=by
  have hp : w.phase<0 := lt_of_not_ge (fun hv=>ht.not_gt (h.inner (h.after_gate hv)).2)
  obtain ⟨u,hq⟩ := N.pivot_of_three h.chart.infty.1 h.regular_roots h.chart.infty.2
  have hs : Ribbon w.f u N.support := .inr ⟨_,hq,rfl⟩
  rcases h.marks hq.zero hq.pos.le with rfl|rfl|rfl
  · exact (hp.not_gt (h.upper_phase hs)).elim
  · exact hq
  exact (hp.not_gt (h.lower_phase hs)).elim
theorem weight_eq {N:Network w.f} (hn:N.Pivot w.q) {q:Plane} (hq:(q,0)∈N.knots) (s:ℝ):
    (force w s).rate w.f (q,0)=s*w.m*q.2:=by
  unfold Weight.rate force Return.divS;rw [Mast.height_rad h hn hq]
  unfold Data.f Data.F;rw [h.one.rectangle]
  simp [Lyap.homD,Lyap.e₁,Lyap.e₂,rect,Data.row];ring
theorem hit_pole {N:Network w.f} (hn:N.Pivot w.q) {q:Plane} (hq:(q,0)∈N.knots)
    (p:Pole w) (hp:0<p.σ*q.1):q.1=p.z*q.2:=by
  have hy:0<q.2:=h.rotQ (.inr ⟨_,hn,rfl⟩) (N.knot_mem hq)
  have ht:=congrArg (fun p:Space=>p.1.1) (N.isSaddle hq).2.1
  rw [compact,Mast.height_rad h hn hq] at ht
  have hc:w.f 4=w.m:=by unfold Data.f Data.F;rw [h.one.rectangle];simp [rect]
  simp [hom,h.k_id,hc,area_eq h] at ht
  have he:poly w (q.1/q.2)=0:=by unfold poly;field_simp;linarith only [ht]
  rw [p.factor] at he
  have hs:0<p.σ*((w.k-1)*(q.1/q.2)+p.j):=by
    rw [mul_add,mul_left_comm,←mul_div_assoc]
    exact add_pos (mul_pos (sub_pos.mpr h.k) (div_pos hp hy)) (p.join h)
  exact (div_eq_iff hy.ne').mp (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (right_ne_zero_of_mul hs.ne')))
theorem source_end {N:Network w.f} (hn:N.Pivot w.q) (hu:test w<0) (p:Pole w) (hp:p.σ=1):
    ∃q:Plane,(q,0)∈N.knots ∧ 0<q.2 ∧ q.1=p.z*q.2 ∧ (1+p.z^2)*q.2^2=1:=by
  have hi:¬N.Interior:=by
    obtain ⟨a,ha⟩:=N.inhabit
    exact fun he=>((he _ (N.knot_mem ha)).ne' ((is_coastal h hn hu).1 _ ha))
  obtain ⟨q,hq,hq'⟩:=(ends hi).1
  rw [Mast.height_rad h hn hq] at hq'
  have he:=hit_pole h hn hq p (by simpa [hp] using hq')
  refine ⟨q,hq,h.rotQ (.inr ⟨_,hn,rfl⟩) (N.knot_mem hq),he,?_⟩
  have hd: q.1^2+q.2^2+0^2=1:=(N.isSaddle hq).1.1
  rw [he] at hd;linarith only [hd]
theorem weighted (ht:tr w.f w.q^2≤4*det w.f w.q) (hu:test w<0) {s:ℝ}
    (hm:0<s*w.m):(force w s).Valid w.f:=by
  constructor
  · intro M N
    obtain ⟨p,hp⟩:=choice h 1 (.inl rfl)
    obtain ⟨x,hx,hx',ha,hb⟩:=source_end h (pivot' h ht M) hu p hp
    obtain ⟨y,hy,hy',hc,hd⟩:=source_end h (pivot' h ht N) hu p hp
    have he:x.2=y.2:=(sq_eq_sq₀ hx'.le hy'.le).mp (mul_left_cancel₀ (show 1+p.z^2≠0 by positivity) (hb.trans hd.symm))
    have hg:x=y:=Prod.ext (by rw [ha,hc,he]) he
    exact ⟨(x,0),hx,by rwa [hg]⟩
  rintro N ⟨x,t⟩ hx
  have hn:=pivot' h ht N
  have he:t=0:=(is_coastal h hn hu).1 _ hx
  subst t
  rw [weight_eq h hn hx]
  exact mul_pos hm (h.rotQ (.inr ⟨_,hn,rfl⟩) (N.knot_mem hx))
end Chambers.Skies.Median.Coast