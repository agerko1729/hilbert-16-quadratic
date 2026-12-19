import CorkFin261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet.Bowing
open Bow
variable {a:Sheet}
def lipValue (a:Sheet):=(1+a.q)*(a.v-a.u)-Bow.J a
theorem denominator (h:a.Side):lipValue a=(A a+a.v)*a.P:=by rw [Bow.key h];unfold lipValue Bow.J;ring
theorem touch (h:a.Side) (ht:lipValue a=0) (hh:a.bears f):reached f:=by
  rw [denominator h,hinge h] at ht
  apply below h _ hh
  exact (sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (add_pos one_pos h.good.1.1).ne')).symm
theorem weak (h:a.Side) (hh:0<tr (a.F 0) (loc a)) (hv:0≤A a+a.v)
    (hn:Twin.Pair.Absent (a.F 0) (loc a)) (hf:a.bears f):reached f:=by
  obtain ⟨z,hz,ht,hN⟩:=fin h hh
  let V:=step a
  let W:=fun x=>lipValue (V x)
  have hi (x:ℝ) (hx:x∈Icc 0 z):Ok a x:=⟨h,hx.1,hx.2.trans_lt hz.2.2⟩
  have hc:ContinuousOn V (Icc 0 z):=fun x hx=>(hi x hx).cont.continuousWithinAt
  have hw:ContinuousOn W (Icc 0 z):=by
    have hv:Continuous lipValue:=by unfold lipValue Bow.J q u v w;fun_prop
    exact hv.comp_continuousOn hc
  have h₀:V 0=a:=first h
  have hW:0≤W 0:=by unfold W;rw [h₀,denominator h];exact mul_nonneg hv h.good.leading.le
  have segment (x:ℝ) (hx:x∈Icc 0 z) (he:∀y∈Icc 0 x,0≤W y):
      (V x).bears f ∧ 0≤A (V x)+(V x).v:=by
    have hsub:Icc 0 x ⊆ Icc 0 z:=Icc_subset_Icc_right hx.2
    have hg:∀y∈Icc 0 x,0≤A (V y)+(V y).v:=by
      intro y hy;have hv:(V y).Side:=(hi _ (hsub hy)).law.inside
      have he:=he _ hy;unfold W at he;rw [denominator hv] at he
      exact nonneg_of_mul_nonneg_left he hv.good.leading
    refine ⟨bears.travel hf (isPreconnected_Icc.image _ (hc.mono hsub)) ?_ ⟨_,left_mem_Icc.mpr hx.1,h₀⟩ ⟨_,right_mem_Icc.mpr hx.1,rfl⟩,hg _ (right_mem_Icc.mpr hx.1)⟩
    rintro _ ⟨y,hy,rfl⟩
    have he:=hi _ (hsub hy)
    apply shore he.law.inside (he.rate hh) (hg _ hy)
    rcases hy.1.eq_or_lt with rfl|hy
    · change Twin.Pair.Absent ((V 0).F _) (loc (V 0));rwa [h₀]
    exact he.passive hy hh hn.none
  have crossing (x:ℝ) (hx:x∈Icc 0 z) (he:W x<0):∃ t∈Ico 0 x,W t=0:=by
    obtain ⟨t,ht,hv⟩:=intermediate_value_Icc' hx.1 (hw.mono (Icc_subset_Icc_right hx.2)) ⟨he.le,hW⟩
    exact ⟨t,⟨ht.1,ht.2.lt_of_ne (fun h=>he.ne (h ▸ hv))⟩,hv⟩
  by_cases ha:∀y∈Icc 0 z,0≤W y
  · obtain ⟨hh,hu⟩:=segment z (right_mem_Icc.mpr ht.le) ha
    exact viaNode hz.law.inside hN hu hh
  push_neg at ha
  obtain ⟨x,hx,hy⟩:=ha
  obtain ⟨v,hv,h₁⟩:=crossing x hx hy
  have hp:IsCompact (Icc 0 z ∩ W ⁻¹' {0}):=isCompact_Icc.of_isClosed_subset
    (hw.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨t,⟨ht,he⟩,hm⟩:=hp.exists_isLeast ⟨v,⟨hv.1,hv.2.le.trans hx.2⟩,h₁⟩
  refine touch (hi _ ht).law.inside he (segment _ ht ?_).1
  intro y hy;by_contra! h'
  obtain ⟨u,hu,he⟩:=crossing _ ⟨hy.1,hy.2.trans ht.2⟩ h'
  exact (hu.2.trans_le hy.2).not_ge (hm ⟨⟨hu.1,hu.2.le.trans (hy.2.trans ht.2)⟩,he⟩)
end Sheet.Bowing
end Chambers.Sct.Inlet
