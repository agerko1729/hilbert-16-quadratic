import SkiesCoastBud261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast
open Chambers.Affine Trine Chart Wheel
variable {w:Data} {f:Coeff} {q:Plane} {a b c:ℝ}
theorem together (h:a*c<0) (ht:a*b<0):0<b*c:=by
  apply pos_of_mul_pos_left _ (sq_nonneg a)
  nlinarith only [mul_pos_of_neg_of_neg h ht]
def Void (w:Data):=∀G,¬(field w.f).PeriodicOrbit G
def Few (f:Coeff) (q:Plane):=¬neutral f ∧ (sizes f q).2=1

theorem Few.flip (h:Few f q):Few (-f) q:=by
  refine ⟨?_,by rw [←sizes_neg];exact h.2⟩
  intro hh;have hg:=reverse_neutral hh;rw [neg_one_smul,neg_neg] at hg;exact h.1 hg
theorem unknotted (h:w.Roots) (ht:Weak w) (hu:test w<0) (ha:a≠0) (hs:Few (atRate w a).f w.q):¬circuit w.f:=by
  let z:=atRate w a
  have hz:z.Roots:=at_roots h a
  have he:z.skew (-a)=w:=by
    rw [←rt_add,show rate z=a from rt ..,add_neg_cancel,show z=atRate w a from rfl,reset,weak_zero h ht]
  have hv:=weak_turn h ht
  rcases ha.lt_or_gt with hn|hp
  · have hh:Wind w z.f:=he ▸ breeze hz (neg_pos.mpr hn)
    exact hh.avoids h hu hv ⟨at_neg h hn,hs⟩
  have hh:Wind w (-z.f):=he ▸ gale hz (neg_neg_of_pos hp)
  exact hh.avoids h hu hv ⟨by rw [Node.neg_tr];exact neg_neg_of_pos (at_pos h hp),hs.flip⟩
theorem horiz (h:w.Roots):(field w.f).T (1,0)=0:=by
  rw [field_T];simp [ang,hom,h.chart.1.2.2.1]
theorem all_weak (h:w.Roots) (ht:Turns w):∀p,Limit.weak w.f p→affine p=w.q:=
  fun _ hh=>weak_unique h ht _ ⟨(finite_zero hh.2.1.ne' hh.1.2).2,hh.2.2⟩
theorem nearby_orbits (h:w.Roots) (ht:Weak w) (hu:test w<0) (hv:Void w) (hs:0<ell w*w.m):
    ∀ᶠ f in 𝓝 w.f,vel f w.q=0→(field f).T (1,0)=0→tr f w.q*ell w<0→
      ((field f).nest w.q).Nonempty ∧ ∀G P x,FourCycles.ReturnAt (field f) G P x→0<ell w*(deriv P x-1):=by
  have hr:=weak_turn h ht
  have hw:=weighted h hr.le hu hs
  obtain ⟨u,hu',hf⟩:=first_mul h ht
  have he:Hopf.first w.f w.q≠0:=by rw [hf];exact mul_ne_zero hu'.ne' (left_ne_zero_of_mul hs.ne')
  obtain ⟨R,hR,hb⟩:=buds h.zn.2.1 ht h.marked.2.1.2 he
  have hd:=(force w (ell w)).shrinks h.regular_roots h.chart.infty.1 hw (all_weak h hr) hv (Metric.ball_mem_nhds _ hR)
  filter_upwards [hb,hd] with f hb hd he hh hj
  obtain ⟨K,hK,hv⟩:=hb he hh (by rw [hf,mul_left_comm];exact mul_neg_of_pos_of_neg hu' hj)
  refine ⟨⟨K,hv.1.1⟩,fun G P x hP=>?_⟩
  by_contra! hn
  have hG:G∈Hopf.small f w.q R:=⟨hP.1,hd G P x hP hn⟩
  rw [hK,mem_singleton_iff] at hG
  subst G
  exact (together (hv.2 _ _ hP) hj).not_ge hn
end Chambers.Skies.Median.Coast