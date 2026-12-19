import InletSpring261

/-! Direct approach to the upper weak sheet without crossing
    the invariant secant. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable {a:Sheet} {b r:ℝ}
def High (z:Steps):=z.1.Valid ∧ z.1.Inner ∧ 0<z.2 ∧ 0<z.1.σ z.2 ∧ 0<z.1.atTrace z.1.v z.2
theorem High.hot {z:Steps} (h:High z):Hot z:=⟨h.1,h.2.1,h.2.2.1,.inl h.2.2.2⟩
theorem High.support {z:Steps} (h:High z) (hw:Warm z):z.1.Supported:=
  h.1.rising_of_seen h.2.1 (hw.seen h.hot) h.2.2.2.1 h.2.2.2.2
namespace High
variable (h:High (a,t))
include h
theorem ascV:0<a.speedV:=mul_pos h.1.1.1 (sub_pos.mpr h.2.1.2.2)
theorem alongV (hr:0≤r) (ht:r*a.speedV<min t (a.σ t)):High (a.liftV t r):=by
  have hh:(a.level (a.w+r)).Inner:=h.2.1
  have hi:=(hh.valid h.1.1 (h.1.sorted.2.1.trans_le (le_add_of_nonneg_right hr)))
  obtain ⟨ht,hσ⟩:=lt_min_iff.mp ht
  refine ⟨hi,hh,sub_pos.mpr ht,?_,?_⟩
  · change 0<(a.level (a.w+r)).σ (t-r*a.speedV)
    rw [a.sweepV];exact sub_pos.mpr hσ
  change 0<(a.level (a.w+r)).atTrace a.v (t-r*a.speedV)
  rw [a.transferV];exact h.2.2.2.2
theorem move (hf:a.Carries f) (hg:Warm (a,t)) (hr:0≤r) (ht:r*a.speedV<min t (a.σ t)):
    (a.level (a.w+r)).Carries f ∧ Warm (a.liftV t r):=by
  let F:=a.liftV t
  have hc:Continuous F:=a.cliftV t
  have hd (s:ℝ) (hs:s∈Icc 0 r):High (F s):=
    h.alongV hs.1 ((mul_le_mul_of_nonneg_right hs.2 h.ascV.le).trans_lt ht)
  have hm (s:ℝ) (hs:s∈Icc 0 r):Warm (F s):=by
    have hi:Warm (F 0):=by rw [show F 0=(a,t) from a.startV t];exact hg
    refine hi.ride hc hs.1 (fun t ht=>(hd _ ⟨ht.1,ht.2.trans hs.2⟩).hot) ?_
    intro u hu hw
    have hh:=hd _ ⟨hu.1,hu.2.trans hs.2⟩
    exact ⟨_,a.runV _,fun x hx=>hh.2.1.lifts hh.1 hh.2.2.2.2 hw.1.le hx⟩
  have he:∀x∈(fun s=>(F s).1) '' Icc 0 r,x.Supported:=by
    rintro _ ⟨s,hs,rfl⟩;exact (hd _ hs).support (hm _ hs)
  refine ⟨hf.transfer (isPreconnected_Icc.image _ hc.fst.continuousOn) he
    ⟨0,⟨le_rfl,hr⟩,congrArg Prod.fst (a.startV t)⟩ ⟨r,⟨hr,le_rfl⟩,rfl⟩,hm _ ⟨hr,le_rfl⟩⟩
theorem easy (hf:a.Carries f) (hg:Warm (a,t)) (hs:0≤a.σ 0):Ridge f:=by
  have hp:0<t:=h.2.2.1
  have hx:0<a.atTrace a.v t:=h.2.2.2.2
  obtain ⟨s,hs',ht⟩:=exists_between (lt_min hp hx)
  obtain ⟨ht,hu⟩:=lt_min_iff.mp ht
  let r:=(t-s)/a.speedV
  have hr:0<r:=div_pos (sub_pos.mpr ht) h.ascV
  have he:r*a.speedV=t-s:=div_mul_cancel₀ _ h.ascV.ne'
  have hm:r*a.speedV<min t (a.σ t):=by rw [he];unfold σ at *;apply lt_min <;>linarith only [hs',hs]
  have hk:0≤(a.level (a.w+r)).σ 0:=by
    have hd:=a.sweepV (t:=t) r
    unfold σ at *;linarith only [hd,hs]
  have hj:0≤(a.level (a.w+r)).atTrace a.v 0:=by
    have hd:=a.transferV (t:=t) r
    unfold atTrace at *;linarith only [hd,he,hu]
  exact (h.move hf hg hr.le hm).1.ridge ⟨h.1.1,h.2.1,hk⟩ hj
end High
end Sheet
end Chambers.Sct.Inlet
