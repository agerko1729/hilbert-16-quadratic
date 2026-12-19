import CorkClose261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet.Bow
variable {a:Sheet}
theorem below (h:a.Side) (ha:lip a=a.v) (hf:a.bears f):reached f:=by
  have hc:Continuous (lower a):=by unfold lower;fun_prop
  have ht:Tendsto (lower a) (𝓝[<] a.v) (𝓝 a):=(hc.tendsto a.v).mono_left nhdsWithin_le_nhds
  have hl:A a+a.v=0:=by
    apply (mul_eq_zero.mp _).resolve_right h.good.leading.ne'
    rw [hinge h,ha,sub_self,mul_zero]
  obtain ⟨hi,hh⟩:=mid h (by linarith only [hl,h.good.sorted.1]) hl.ge
  have hb:∀ᶠ b in 𝓝 a,b.bears f:=(camp.tendsto a).eventually (eventually_eventually_nhds.mpr hf)
  have hp:∀ᶠ x in 𝓝[<] a.v,x∈Ioo a.u a.v:=Ioo_mem_nhdsLT h.good.sorted.1
  obtain ⟨x,hx,hy,hs,hb⟩:=(hp.and (ht.eventually (((cs h).eventually_const_lt hi).and ((hh.near h).and hb)))).exists
  have hw:(lower a x).Stair:=⟨hx.1,hx.2.trans h.split.1,h.split.2⟩
  have hz:(lower a x).Side:=⟨hw.valid h.good.1,hw.2⟩
  refine ⟨_,⟨hz,lt_of_not_ge ?_,hy,hs⟩,hb⟩
  intro he
  have hv:lip a≤x:=(threshold hz).mp he
  exact hx.2.not_ge (ha ▸ hv)
theorem viaNode (h:a.Side) (hh:stableNode a) (hv:0≤A a+a.v) (hf:a.bears f):reached f:=by
  have hl:a.u<lip a:=lt_add_of_pos_right _ (div_pos (hh.positive h) (add_pos one_pos h.good.1.1))
  have hk:lip a≤a.v:=(threshold h).mp hv
  have hz:∀x∈Icc (lip a) a.v,(lower a x).WarmSplit:=by
    intro x hx;obtain ⟨hu,hs⟩:=hh.down h ⟨hl.trans_le hx.1,hx.2⟩
    exact warmNode hu hs ((threshold hu).mpr hx.1)
  have ha:=left_mem_Icc.mpr hk
  have hc:Continuous (lower a):=by unfold lower;fun_prop
  apply below (hz _ ha).1 rfl
  apply bears.travel hf ((isPreconnected_Icc (a:=lip a) (b:=a.v)).image _ hc.continuousOn) _ ⟨_,right_mem_Icc.mpr hk,rfl⟩ ⟨_,ha,rfl⟩
  rintro _ ⟨x,hx,rfl⟩;exact (hz _ hx).ashore
end Sheet.Bow
end Chambers.Sct.Inlet
