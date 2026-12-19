import SkiesGustDecline261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Gust
open Chambers.Affine Trine Chart Wheel
variable {w z:Data} {d u t:ℝ} {f:Coeff}
def Off (d:ℝ) (w:Data):=0<d*rate w ∧ 0<d*w.m
def found (d:ℝ) (w:Data):Set ℝ:={t|Off d (atRate w t)∧ Wake (atRate w t)}
theorem poss (d:ℝ) (w:Data) (t:ℝ):Possible d (atRate w t)↔Possible d w:=by simp only [Possible,reset]
theorem reset_found (d:ℝ) (w:Data) (t:ℝ):found d (atRate w t)=found d w:=by simp only [found,reset]
theorem at_m (w:Data) (t:ℝ):(atRate w t).m=w.m+t-rate w:=by unfold atRate Data.skew Data.m Data.N;ring
theorem off_forward (h:Off d (atRate w u)) (ht:d*u≤d*t):Off d (atRate w t):=by
  simp only [Off,rt,at_m] at h ⊢
  exact ⟨h.1.trans_le ht,by linarith only [ht,h.2]⟩
theorem off_near (h:Off d w):∀ᶠ t in 𝓝 (0:ℝ),Off d (atRate w (rate w+t)):=by
  have hr:Continuous (fun t:ℝ=>d*(rate w+t)):=by fun_prop
  have hm:Continuous (fun t:ℝ=>d*(atRate w (rate w+t)).m):=by simp only [at_m];fun_prop
  filter_upwards [hr.continuousAt.eventually_const_lt (by simpa using h.1),hm.continuousAt.eventually_const_lt (by simpa using h.2)]
    with t hu hv
  exact ⟨by rwa [rt],hv⟩
variable (h:w.Roots)
include h
theorem Off.signed (ho:Off d w):0<d*tr w.f w.q:=by
  apply pos_of_mul_pos_right _ h.hC.le
  rw [mul_left_comm,h.tq];exact ho.1
theorem alone (ha:¬Possible d w) (hu:test w<0) (he:Off d w):¬Ray.Twice w.profileC.field w.q:=by
  rw [←h.spec];intro h'
  apply ha
  refine ⟨rate w,?_⟩;rw [rt_self]
  exact ⟨⟨h,hu,same_sign he.1 he.2,h'⟩,he.1⟩
theorem quiet (ha:¬Possible d w) (hu:test w<0) (he:Off d w) (hv:Wake w):
    ∃p∈disk,(force w d).Point w.f p:=by
  obtain ⟨x,hx⟩:=hv.ray h
  have hz:=mark_ray h
  have hm:=level_ray h
  have hp:=alone h ha hu he
  have hh:d*(deriv (FourCycles.rayReturn w.profileC.field w.q) x-1)≤0:=by
    rcases mul_pos_iff.mp (he.signed h) with ht|ht
    · exact mul_nonpos_of_nonneg_of_nonpos ht.1.le (sub_nonpos.mpr (hx.ceiling hz hm (mark_trace h ht.2) hp))
    have hr:w.profileC.field.trace w.q<0:=by rw [←h.spec,field_trace];exact ht.2
    exact mul_nonpos_of_nonpos_of_nonneg ht.1.le (sub_nonneg.mpr (hx.floor hz hm hr hp))
  obtain ⟨G,hG,_,hr⟩:=hx.realize hz hm
  rw [←h.spec] at hr hh
  have hj:FourCycles.launch w.q x∈G∩FourCycles.markRay w.q:=hG.symm ▸ mem_singleton _
  exact ⟨_,Lift.up_disk _,(force w d).point_of hr hh hj.1⟩
theorem farther (ha:¬Possible d w) (hu:test w<0) (he:Off d w) (hv:Wake w):
    ∃t∈found d w,d*rate w<d*t:=by
  obtain ⟨x,hx⟩:=hv.ray h
  have hh:=off_near he
  have hq:∀ᶠ t in 𝓝 (0:ℝ),¬Ray.Twice (w.profileC.tipped t).field w.q:=by
    filter_upwards [hh] with t ht
    rw [←rt_tip h t]
    exact alone (at_roots h _) (mt (poss ..).mp ha) hu ht
  have hg:∃t,0<d*t∧Off d (atRate w (rate w+t))∧(w.profileC.tipped t).HasOrbit w.q:=by
    rcases mul_pos_iff.mp (he.signed h) with ht|ht
    · have hp:=hx.extends (mark_ray h) (level_ray h) (mark_trace h ht.2) hq
      obtain ⟨t,h₁,h₂,h₃⟩:=(eventually_mem_nhdsWithin.and ((hh.filter_mono nhdsWithin_le_nhds).and hp)).exists
      exact ⟨t,mul_pos ht.1 h₁,h₂,h₃⟩
    have hr:w.profileC.field.trace w.q<0:=by rw [←h.spec,field_trace];exact ht.2
    have hp:=hx.retreats (mark_ray h) (level_ray h) hr hq
    obtain ⟨t,h₁,h₂,h₃⟩:=(eventually_mem_nhdsWithin.and ((hh.filter_mono nhdsWithin_le_nhds).and hp)).exists
    exact ⟨t,mul_pos_of_neg_of_neg ht.1 h₁,h₂,h₃⟩
  obtain ⟨t,ht,h₁,h₂⟩:=hg
  rw [←rt_tip h t] at h₂
  have hr:=at_roots h (rate w+t)
  obtain ⟨G,hG,hm⟩:=h₂
  refine ⟨rate w+t,⟨h₁,G,?_,hm,hr.zn.2.1⟩,by linarith only [ht]⟩
  rwa [hr.spec]
end Chambers.Skies.Median.Coast.Gust