import CrowdThreadAxis261
/-! Detuning at the weak alignment. The inverse affine
frame brings the whole path back to centered fields. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
variable {P : SecPair.Base} {f : Coeff}

theorem align_approach {g : Coeff} {p : Offset.Raw} {m : Plane} {A : Matrix2} {x : ℝ}
    (h : Hopf.approaches f g) (hA : Pushes A m g p.make) (hd : 0<determinant A)
    (ho : Model p) (hg : p.g=0) (hz : vel p.make m=0) (hy : 0<m.2) (ht : tr p.make m=0)
    (hx : 0<x) (h₁ : vel p.make (x,0)=0) (h₂ : det p.make (x,0)<0) : Landed f := by
  let M:=inv A
  let u:= -act M m
  have hp := det_inv_pos hd
  let F := fun t=>change M u (shear p t).make
  have hc : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 g) := by
    have he := hA.inverse.unique (change_spec M u _ hp.ne')
    rw [he]
    exact ((change_contAt continuousAt_const continuousAt_const continuousAt_id hp.ne').tendsto.comp
      (shear_limit p)).mono_left nhdsWithin_le_nhds
  have ha : ∀ᶠt in 𝓝 (0:ℝ),Model (shear p t) := by
    have hh : Continuous (fun t : ℝ=>(p.B+t)^2+4*(1-p.q)*p.C) := by fun_prop
    filter_upwards [hh.continuousAt.eventually_lt_const (show (p.B+0)^2+4*(1-p.q)*p.C<0 by simpa using ho.gap)] with t ht
    exact ⟨ho.lo,ho.hi,ht⟩
  obtain ⟨t,ht',hh,hi⟩ := (eventually_mem_nhdsWithin.and ((hc.eventually h).and
    (ha.filter_mono nhdsWithin_le_nhds))).exists
  have hf : Pushes M u (shear p t).make (F t) := change_spec _ _ _ hp.ne'
  have hM : act M m+u=0 := add_neg_cancel _
  have hv := (Parity.shear_zero_iff p t m).mpr hz
  have htr : 0<tr (shear p t).make m := by
    rw [axis_trace hg hz hy.ne'] at ht
    rw [axis_trace (show (shear p t).g=0 from hg) hv hy.ne']
    change 0<p.d+(p.B+t)*m.2
    linarith only [ht,mul_pos (show 0<t from ht') hy]
  have hj : JoinedIn U f (F t) := hh ⟨by rw [←hM,hf.forward,hv,act_zero,hM],by rw [←hM,(hf.eigenvalues m).1];exact htr⟩
  have hk : det (shear p t).make (x,0)<0 := by simpa [det,Offset.Raw.make,shear] using h₂
  obtain ⟨y,hy⟩:=hi.ground hg ((Parity.shear_zero_iff p t _).mpr h₁) hk hx hv hy htr
  exact ⟨_,_,_,_,hy,hj.trans (hf.joined hp hy.regular).symm⟩

theorem Lobe.axis_join (w : Lobe P) (hr : 0<P.r) (ha : landing P=0) (hf : Hopf.approaches f P.W) : Landed f := by
  obtain ⟨hg,_,he,_⟩:=w.clear_axis hr ha
  let k:=w.at_zero.push
  apply align_approach hf k w.at_zero.direct w.at_zero.model hg w.chart.pin w.chart.high _ hr
  · rw [←he,k.forward,w.post.1,act_zero]
  · rw [←he,(k.eigenvalues _).2];exact w.post.2
  simpa only [act_zero,zero_add] using (k.eigenvalues 0).1.trans (SecWeak.origin ..).2.1

theorem Lobe.from_right (w : Lobe P) (hr : 0<P.r) (hd : P.d<0) (ha : 0≤landing P)
    (hf : Hopf.approaches f P.W) : Landed f := by
  let s:= -P.x*P.r
  have hs : 0<s := mul_pos (by unfold SecPair.Base.d at hd;linarith only [hd,hr]) hr
  have ht : s≤P.a := by unfold s landing at *;linarith only [ha]
  let F:=make P.x P.u P.r
  have hc : Continuous F := by unfold F make;fun_prop
  have hw (t) (h : t∈Icc s P.a) : Lobe (F t) :=
    ⟨w.definite,(make_a ..).symm ▸ hs.trans_le h.1,(make_a ..).symm ▸ h.2.trans_lt w.radial⟩
  have he (t) : landing (F t)=t-s := by unfold landing;rw [show (F t).a=t from make_a ..];change t+P.x*P.r=t-s;unfold s;ring
  have hk : landing (F s)=0 := by rw [he,sub_self]
  have hm (t) (h : t∈Icc s P.a) : Hopf.available (F t).W := by
    let b:=hw t h
    rcases h.1.eq_or_lt with hh|hh
    · subst t;exact b.axis_available hr hk hd
    have ho:=b.reverse_sign hr hd.le
    have hq:=b.clean_of (b.reverse_clear hr (by rw [he];exact sub_pos.mpr hh) ho) (b.silent hd ho)
    exact Node.Elliptic.clean_available hq ((F t).value.trans_lt ho)
  apply (hw s (left_mem_Icc.mpr ht)).axis_join hr hk
  refine Bench.go isPreconnected_Icc hc.continuousOn hm (right_mem_Icc.mpr ht) (left_mem_Icc.mpr ht) ?_
  rwa [show F P.a=P from make_self P]

theorem Lobe.from_zero (w : Lobe P) (hr : P.r=0) (hd : P.d<0) (hf : Hopf.approaches f P.W) : Landed f := by
  let F:=fun t=>make P.x P.u t P.a
  have hc : Continuous F := by unfold F make;fun_prop
  have he : F 0=P := by unfold F;rw [←hr,make_self]
  have ha : Continuous landing := by unfold landing SecPair.Base.a SecWeak.A SecPair.Base.x SecPair.Base.r SecPair.Base.u SecPair.Base.v;fun_prop
  have hp : 0<landing P := by simpa [landing,hr] using w.peg
  have ht : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 P) := by rw [←he];exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hu := ht.eventually (w.near.and ((ha.continuousAt.eventually_const_lt hp).and
      ((SecPair.Base.cont_trace.continuousAt.eventually_lt_const hd).and ((SecPair.Base.contW.tendsto P).eventually hf.near))))
  obtain ⟨t,ht,w,hp,hd,hf⟩ := (eventually_mem_nhdsWithin.and hu).exists
  exact w.from_right ht hd hp.le hf

theorem Bench.Thread.joins (w : Bench.Thread P) (h : Hopf.approaches f P.W) : Landed f := by
  obtain ⟨Q,a,hr,hf⟩:=w.cross h
  exact a.toLobe.from_zero hr a.post hf
end Chambers.Fence.Crowd
