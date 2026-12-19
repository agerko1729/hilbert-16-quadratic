import WashZone261
import FourCycles.OrderedFour
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Wheel.Wash
open Chambers.Affine
variable {f g:Coeff} {K:Set Plane} {x:ℝ→Plane} {v p:Plane} {t a b:ℝ}
open FourCycles Confinement
variable {F:FourCycles.Field} {m:Plane} {y:ℝ}
def peg (y:ℝ):Plane:=(y,0)
theorem peg_axis (y:ℝ):y • peg 1=peg y:=by simp [peg]
theorem peg_ratio (hb:b≠0):(a/b) • peg b=peg a:=by simp [peg,hb]
theorem beyond (hb:0<b) (hk:peg b∈K) (he:peg a∈inner K):a<b:=
    (div_lt_one hb).mp (inner_lt hk (by rw [peg_ratio hb.ne'];exact he))
theorem before (hb:0<b) (hk:peg b∈rim K) (ha:0≤a) (h:a<b):peg a∈inner K:=by
  rw [←peg_ratio hb.ne']
  exact rim_inner hk ⟨div_nonneg ha hb.le,(div_lt_one hb).mpr h⟩
structure Bay (F:FourCycles.Field) (m:Plane) (K:Set Plane):Prop where
  good:m∈F.good
  line:∀ y,0<y → 0<(F.eval (launch m y)).2
  guarded:∃ f g,field g=F.about m ∧ Guard f K ∧ Rotor g ∧ Enters g f K ∧ RadialPull g K
theorem Bay.ray (h:Bay F m K) (ht:0<t) (hk:peg t∈closure (inner K)):
    HasRay F m t ∧ peg (rayReturn F m t)∈inner K:=by
  obtain ⟨f,g,he,hf,hg,hi,hs⟩:=h.guarded
  have hv:0<spin g (peg t):=by
    have ha:=h.line t ht
    unfold spin
    rw [←field_eval,he,FourCycles.Field.eval_about]
    simpa [peg,launch,Affine.wedge] using mul_pos ht ha
  obtain ⟨D,hD,h₁,h₂,h₃⟩:=secure hf hg hi hs hk hv
  rw [he] at h₁ h₂
  obtain ⟨⟨y,v⟩,⟨_,hy,hv⟩,hh⟩:=puncture_hit hD h₁ h.good h₂ h₃ ⟨ht,rfl⟩
  change v=0 at hv
  subst v
  have hu:=FourCycles.Field.about_hit hh
  have hr:=rayReturn_eq hy hu
  refine ⟨⟨ht,hr.symm ▸ hy,(h.line t ht).ne',by rw [hr];exact (h.line y hy).ne',by rw [hr];exact hu⟩,?_⟩
  rw [hr]
  rw [←he] at hh
  obtain ⟨T,hT,z,ha,hb,hz,_⟩:=hh
  change (y,0)∈inner K
  rw [←hb]
  exact entered hf hi hz (ha.symm ▸ hk) hT
theorem Bay.maximum (h:Bay F m K) (ha:0<a) (hk:peg a∈rim K):Confinement.delta F m a<0:=
  sub_neg.mpr (beyond ha hk.1 (h.ray ha (Guard.rim_closure hk)).2)
theorem Bay.bound (h:Bay F m K) (ha:0<a) (hk:peg a∈inner K):
    ∃ b,a<b ∧ Confinement.delta F m b<0 ∧ ∀t∈Ioc 0 b,HasRay F m t:=by
  obtain ⟨f,_,_,hf,_⟩:=h.guarded
  obtain ⟨b,hb,he⟩:=hf.point (show peg 1≠0 by simp [peg])
  rw [peg_axis] at he
  refine ⟨b,beyond hb he.1 hk,h.maximum hb he,fun t ht=>?_⟩
  apply (h.ray ht.1 ?_).1
  rcases ht.2.eq_or_lt with rfl|hv
  · exact Guard.rim_closure he
  exact subset_closure (before hb he ht.1.le hv)
end Chambers.Wheel.Wash