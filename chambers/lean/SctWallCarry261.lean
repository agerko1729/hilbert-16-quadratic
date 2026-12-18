import SctWallInner261
import SctWallStop261

/-! The clean side of the wall propagates a chamber
    without assuming clean dynamics on the wall itself. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecWeak.Contact.Motion
open Sct (Base RawBase)
variable (m : Motion) (L : ℝ)

def rawOffset (p : Plane) :=
  (m.edge p.2).slice (m.D (-p.2)+small L p.1 p.2)

theorem cont_rawOffset : Continuous (m.rawOffset L) := by
  have :=m.cA;have:=m.cB;have:=m.cD;have:=m.cH
  unfold rawOffset Base.slice edge Base.a Base.b Base.h small;fun_prop

variable {m} {r s t : ℝ} {f : Coeff}

theorem offset_sign (h : ∀ t∈Icc 0 s, m.clearEdge t) :
    ∀ᶠ r in 𝓝 (0:ℝ),∀ t∈Icc 0 s, (m.offset L r t).first<0 ∧ 0<(m.rawOffset L (r,t)).poly 0 := by
  have hf : Continuous (fun q : Plane => (m.offset L q.1 q.2).first) :=
    show Continuous (fun q => ((m.rawOffset L q).embed 0).first) from Base.cont_first.comp ((m.cont_rawOffset L).prodMk (continuous_const (y:=(0:ℝ))))
  have hp : Continuous (fun q : Plane => (m.rawOffset L q).poly 0) := by
    have hq : Continuous (fun u : RawBase => u.poly 0) := by
      unfold RawBase.poly RawBase.embed Base.cubic Base.a Base.b Base.h Base.d;fun_prop
    exact hq.comp (m.cont_rawOffset L)
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t ht
  apply ((isOpen_lt hf continuous_const).inter (isOpen_lt continuous_const hp)).eventually_mem
  have hk:=h t ht
  have he : m.rawOffset L (0,t)=(m.edge t).1 := by
    unfold rawOffset small;rw [zero_mul,add_zero];rfl
  change ((m.rawOffset L (0,t)).embed 0).first<0 ∧ 0<(m.rawOffset L (0,t)).poly 0
  rw [he]
  refine ⟨hk.2.2.2.2,?_⟩
  have hv := mul_neg_of_neg_of_pos hk.2.2.2.1 (pow_pos hk.2.2.1 2)
  simp [RawBase.poly,RawBase.embed,Base.cubic,Base.h,Base.d,edge,H]
  linarith only [hv]

theorem offset_valid (hc : m.clearEdge t) (hr : 0<r) (hv : 0<(m.rawOffset L (r,t)).poly 0) :
    (m.offset L r t).Valid := by
  have hq : (m.rawOffset L (r,t)).poly (m.T (-t))<0 := by
    have hh:=(m.edge t).diff (m.D (-t)+small L r t) (m.D (-t)) (m.T (-t))
    change (m.rawOffset L (r,t)).poly (m.T (-t))-(m.edge t).cubic (m.edge t).z=_ at hh
    rw [(m.edge_wall _).1,sub_zero] at hh
    rw [hh]
    exact mul_neg_of_neg_of_pos (by unfold small;linarith only [mul_pos hr (Real.exp_pos (-L*t))]) (by positivity)
  obtain ⟨_,hz,he⟩ := RawBase.descend hc.2.2.1 hv hq
  exact he.valid hz.1 hc.1

theorem offset_carry (hc : ∀ t∈Icc 0 s, m.clearEdge t) (hr : 0<r) (hm : (m.inner L r).Road s)
    (hh : ∀ t∈Icc 0 s, (m.offset L r t).first<0 ∧ 0<(m.rawOffset L (r,t)).poly 0)
    (hv : (m.offset L r 0).Pure) (hf : (m.offset L r 0).Chosen f) :
    (m.offset L r s).Pure ∧ (m.offset L r s).Chosen f := by
  have he (t) (ht : t∈Icc 0 s) := offset_valid L (hc t ht) hr (hh t ht).2
  have hx : ContinuousOn (m.offset L r) (Icc 0 s) := by
    intro t ht
    have h₁ : ContinuousAt RawBase.lift (m.rawOffset L (r,t)) := (he t ht).root.contLift
    have h₂ : Continuous (fun t => m.rawOffset L (r,t)) := (m.cont_rawOffset L).comp (continuous_const.prodMk continuous_id)
    exact (h₁.comp (f:=fun t=>m.rawOffset L (r,t)) h₂.continuousAt).continuousWithinAt
  have ha : ∀ Q∈m.offset L r ''Icc 0 s,Q.Calm := by
    rintro _ ⟨t,ht,rfl⟩
    have hq : (m.inner L r).Road t := ⟨ht.1,fun x hh=>hm.2 x ⟨hh.1,hh.2.trans ht.2⟩⟩
    exact hv.calm.transport hq (m.inner_model _ _ _) (m.inner_model _ _ _) (he _ ht).loose (hh t ht).1
  have h₁ := mem_image_of_mem (m.offset L r) (left_mem_Icc.mpr hm.1)
  have h₂ := mem_image_of_mem (m.offset L r) (right_mem_Icc.mpr hm.1)
  exact ⟨⟨he _ (right_mem_Icc.mpr hm.1),(ha _ h₂).2⟩,hf.wall (isPreconnected_Icc.image _ hx) ha h₁ h₂⟩

theorem carry_wall (hs : 0≤s) (hc : ∀ t∈Icc 0 s, m.clearEdge t)
    (hf : (m.edge 0).Raised f) : (m.edge s).Raised f := by
  obtain ⟨L,hL⟩ := inner_road hs hc
  let k := fun x => (x-m.D (-s))/Real.exp (-L*s)
  have hk : Continuous k := by unfold k;fun_prop
  have he : k (m.edge s).d=0 := by change (m.D (-s)-m.D (-s))/_=0;simp
  have hpos : ∀ᶠ x in 𝓝[>] (m.edge s).d,0<k x :=
    (eventually_mem_nhdsWithin (s:=Ioi (m.edge s).d)).mono fun _ h=>div_pos (sub_pos.mpr h) (Real.exp_pos _)
  have ht : Tendsto k (𝓝[>] (m.edge s).d) (𝓝 0) := he ▸ (hk.tendsto _).mono_left nhdsWithin_le_nhds
  have hh : Tendsto (fun x=>(m.edge 0).d+k x) (𝓝[>] (m.edge s).d) (𝓝[>] (m.edge 0).d) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,hpos.mono (fun _ h=>lt_add_of_pos_right _ h)⟩
    simpa only [add_zero] using ht.const_add (m.edge 0).d
  filter_upwards [hpos,ht.eventually (offset_sign L hc),hh.eventually hf] with x hr hp he
  have hstart : m.offset L (k x) 0=(m.edge 0).lower ((m.edge 0).d+k x) := by
    unfold offset small;rw [mul_zero,Real.exp_zero,mul_one];rfl
  have hstop : m.offset L (k x) s=(m.edge s).lower x := by
    unfold offset small k;rw [div_mul_cancel₀ _ (Real.exp_ne_zero _),add_sub_cancel]
  rw [←hstart] at he
  rw [←hstop]
  exact offset_carry L hc hr (hL _ hr) hp he.1 he.2

end Chambers.SecWeak.Contact.Motion

namespace Chambers.Sct.Base
open SecWeak.Contact (Motion)
variable {f : Coeff}

def doubledWall (f : Coeff) := ∃ m : Motion,∃ s,m.Collision s ∧ ∀ t∈Ico 0 s,(m.edge t).Raised f

theorem frontHigh.alternative (hf : frontHigh f) : negativeAccess f ∨ doubledWall f := by
  obtain ⟨P,v,hc,_,ht⟩ := hf
  obtain ⟨Q,h,hf⟩:=v.touch ht hc
  let m:=Q.path
  have he : (m.edge 0).Raised f := h.start.symm ▸ hf
  rcases Motion.stop_edge h.clear with ⟨s,hs,ho,hd⟩|⟨s,hc⟩
  · have hu:=Motion.carry_wall hs ho he
    obtain ⟨t,ht,hv,h⟩ := ((show ∀ᶠ t in 𝓝[>] (m.edge s).d,t∈Ioo (m.edge s).d 0 from Ioo_mem_nhdsGT hd).and hu).exists
    exact .inl ⟨(m.edge s).lower t,hv.1,ht.2,h⟩
  exact .inr ⟨m,s,hc,fun t ht=>Motion.carry_wall ht.1 (fun u hu=>hc.hits.2 u ⟨hu.1,hu.2.trans_lt ht.2⟩) he⟩

end Chambers.Sct.Base
