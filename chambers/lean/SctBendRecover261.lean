import SctBendScale261

/-! Every negative-bend simultaneous collision
    reached by the angular deformation is in the
    two-parameter model. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Cut
open Bend
variable {P : Base} {r : ℝ}

theorem Far.recover (h : Far P r) (m : Data)
    (ha : m.A=bend P r) (hd : m.D=drift P r) (hv : m.V=load P r) :
    m.Basic ∧ m.r=r ∧ m.sec P.z=P := by
  have hh : m.A+m.D<0:=by rw [ha,hd];exact add_neg h.scores.1 h.scores.2.2
  have hr : m.r=r:=by
    apply (div_eq_iff hh.ne).mpr
    change -m.V=r*(m.A+m.D)
    rw [ha,hd,hv];unfold bend drift load Base.mass;ring
  have hB : m.Basic:=⟨hh,by rw [hr,ha];exact h.scores.1.trans h.pos⟩
  have hs : m.c=Cut.scale P r := by
    apply mul_right_cancel₀ (sub_pos.mpr hB.2).ne'
    rw [hB.value,hr,ha]
    unfold Cut.scale bend;field_simp [h.length.ne'];unfold reach;rw [h.b];ring
  have hm : m.a=P.a:=by
    rw [Data.a,ha,hd,hs]
    unfold bend drift Base.mass Cut.scale
    field_simp [h.length.ne'];rw [h.b];ring
  have hn : m.d=P.d:=by
    rw [Data.d,hr,hv,ha,hs]
    unfold bend load Cut.scale
    field_simp [h.length.ne'];unfold reach;ring
  refine ⟨hB,hr,?_⟩
  rw [Data.sec,hr,hm,hn,←h.h,←h.b]
  rfl

theorem Far.higher (h : Far P r) (hc : P.cubic P.z=0) (hw : P.k=P.w)
    (hz : 0<P.z) (hu : P.d<2*P.z) : r<P.z := by
  obtain ⟨hd,he⟩:=patch_eq (zero_lt_one.trans h.a) h.b h.h hc hw
  have hh : (2*P.z-(patch P.z r).d)*den P.z r=2*(P.z-r)*(r*P.z+1) := by
    simp only [patch,Base.d];field_simp [hd.ne']
    unfold den num;ring
  rw [he] at hh
  have hh := pos_of_mul_pos_left (hh ▸ mul_pos (sub_pos.mpr hu) hd)
    (show 0≤r*P.z+1 by have:=h.pos;positivity)
  linarith only [hh]

theorem Far.locate (h : Far P r) (hc : P.cubic P.z=0) (hw : P.k=P.w)
    (hz : 0<P.z) (hu : P.d<2*P.z) (he : P.first<0) :
    ∃ x : Knob,x.area ∧ 0<x.m.amp ∧ x.P=P := by
  let t:=(1+r*P.z)/(P.z-r)
  have hn:=sub_pos.mpr (h.higher hc hw hz hu)
  have ht : r<t:= by
    apply (lt_div_iff₀ hn).mpr
    linarith only [sq_nonneg r]
  have ht' :=h.pos.trans ht
  have ht'' : (1+r*t)/(t-r)=P.z:= by
    apply (div_eq_iff (sub_pos.mpr ht).ne').mpr
    unfold t;field_simp;ring
  let x : Knob := (t,load P r)
  let m : Data := ⟨bend P r,drift P r,load P r,x.η⟩
  obtain ⟨hB,hr,hs⟩:=h.recover m rfl rfl rfl
  have hq : m.angular t=P.z:=by rw [Data.angular,hr,ht'']
  have hp:=hB.both (hr.symm ▸ ht)
  simp only [hq,hs] at hp
  obtain ⟨ha,hd⟩:=hp.mp ⟨hc,hw⟩
  unfold Data.value Data.M at ha;unfold Data.slope Data.M at hd
  have hA : x.A=m.A:=by
    change -t*(t^2-1-m.V)/2=m.A
    linear_combination -ha-t*hd/2
  have hD : x.D=m.D:=by
    change -(3*t^2+1+m.V)/(2*t)=m.D
    apply (div_eq_iff (by positivity)).mpr
    linarith only [hd]
  have hM : x.m=m:=by unfold Knob.m;rw [hA,hD];rfl
  have hP : x.P=P:=by rw [Knob.P,Knob.z,hM,show x.t=t from rfl,hq,hs]
  have hV : 1<2*x.V:=h.scores.2.1
  have hw : 1+x.V<t^2:=by
    have hn : x.A<0 := hA.trans_lt h.scores.1
    change -t*(t^2-1-x.V)/2<0 at hn
    by_contra! hg
    linarith only [hn,mul_le_mul_of_nonneg_left hg ht'.le]
  have hv : 1≤x.t:=by change 1≤t;nlinarith only [ht',hw,hV]
  have ha : 0<m.V+m.A*(m.A+m.D) := add_pos (show 0<x.V by linarith only [hV])
    (mul_pos_of_neg_of_neg h.scores.1 hB.1)
  have hh : 0≤m.d:= by
    have hd : (m.sec P.z).d=P.d:=congrArg Base.d hs
    exact h.positive.trans_eq hd.symm
  refine ⟨x,⟨hv,hV.le,hw.le,?_⟩,?_,hP⟩
  · rw [hM,←hB.trace_id];exact mul_nonneg hh ha.le
  rw [hM]
  have hf:=hB.first P.z
  rw [hs] at hf
  exact pos_of_mul_neg_right (hf ▸ he) (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
end Chambers.Sct.Cut