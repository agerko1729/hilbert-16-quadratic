import HingeQuiet261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
variable {d t s k l h:ℝ}
variable {T:ℝ}
def Pinned (f:Coeff):=vel f 0=0 ∧ vel f pole=0
theorem Land.pin (h:Land f):Pinned f:=⟨h.axis.zero,h.hot.1⟩
theorem Pinned.leg (h:Pinned f) (k d t:ℝ):Pinned (leg f k d t):=⟨persists h.1 _ _ _,persists h.2 _ _ _⟩
theorem Land.near (h:Land f):∀ᶠg in 𝓝 f,Pinned g→Land g:=by
  have hc:Continuous (fun f:Coeff=>det f 0*4-tr f 0^2):=by unfold det tr;fun_prop
  have hd:Continuous (fun f:Coeff=>(jac f 0).1.2):=by unfold jac;fun_prop
  have ht:0<det f 0*4-tr f 0^2:=by
    have hh:=h.axis.1.2;rw [field_trace,field_det] at hh;linarith only [hh]
  have hP:ContinuousAt (fun g:Coeff=>(g,pole)) f:=by fun_prop
  filter_upwards [Zeros.leading_persists (leading_of_good_infinity h.room.inf),
    hc.continuousAt.eventually_const_lt ht,hd.continuousAt.eventually_const_lt h.axis.2.2,
    hP.eventually (Zeros.det_continuous.continuousAt.eventually_lt_const h.hot.2.1),
    hP.eventually (Zeros.tr_continuous.continuousAt.eventually_const_lt h.hot.2.2.1),
    hP.eventually h.hot.2.2.2.near] with g hl hg hd h₁ h₂ h₃ hk
  refine ⟨hl.2.trans h.low,⟨⟨(field_eval ..).trans hk.1,?_⟩,hk.2,hd⟩,hk.2,h₁,h₂,h₃⟩
  rw [field_trace,field_det];linarith only [hg]
theorem tube (hw:∀t∈Icc s T,Land (leg f k 0 t)):
    ∀ᶠw in 𝓝 (f,(0:ℝ)),∀t∈Icc s T,Pinned w.1→Land (leg w.1 k w.2 t):=by
  have ha:Continuous (fun w:(Coeff×ℝ)×ℝ=>leg w.1.1 k w.1.2 w.2):=
    leg_cont continuous_fst.fst k continuous_fst.snd continuous_snd
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t ht
  exact ((ha.tendsto ((f,0),t)).eventually (hw _ ht).near).mono fun _ h hk=>h (hk.leg _ _ _)
theorem warm (h:Land f) (ht:0≤tr f 0) (hd:0≤d) (hs:0<s):0<tr (leg f k d s) 0:=by
  rw [leg,tr_eq];exact add_pos_of_nonneg_of_pos ht (mul_pos hs (rise h hd))
theorem Land.lanes (h:Land f) (ht:0≤tr f 0):∃T>0,∃ε>0,∀ᶠg in 𝓝 f,
    Land g→0≤tr g 0→∀d∈Ioo 0 ε,Route (leg g 1 d) T:=by
  obtain ⟨T,hT,hq⟩:=lower_stop h
  have hg:=tube (s:=0) (T:=T) (fun t h' => upper h ht ⟨h'.1,h'.2.trans_lt hT.2⟩)
  have hc:Continuous (fun w:Coeff×ℝ=>leg w.1 1 w.2 T):=leg_cont continuous_fst 1 continuous_snd continuous_const
  obtain ⟨U,hU,V,hV,hUV⟩:=mem_nhds_prod_iff.mp (hg.and ((hc.tendsto (f,0)).eventually hq))
  obtain ⟨a,b,ha,hb⟩:=mem_nhds_iff_exists_Ioo_subset.mp hV
  refine ⟨T,hT.1,b,ha.2,?_⟩
  filter_upwards [hU] with g hg hl htr d hd
  obtain ⟨h₁,h₂⟩:=hUV (a:=(g,d)) ⟨hg,hb ⟨ha.1.trans hd.1,hd.2⟩⟩
  exact ⟨hT.1,leg_cont continuous_const 1 continuous_const continuous_id,
    fun t ht=>h₁ t ht hl.pin,fun t ht=>warm hl htr hd.1.le ht.1,
    fun _ _ ht=>turning _ _ hd.1 ht,h₂ (h₁ T ⟨hT.1.le,le_rfl⟩ hl.pin) (warm hl htr hd.1.le hT.1)⟩

end Chambers.Hinge
