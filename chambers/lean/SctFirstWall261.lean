import SctMapOrder261
import SctRowBounds261

/-! The first angular obstruction on the positive
    middle-root branch has a simple negative third
    root. Every field on the preceding open segment
    is clean and selects the original component. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Base
open SecWeak.Contact (Motion Variation)
variable {P : Base} {t : ℝ} {f : Coeff}

structure Junction (P : Base) : Prop where
  gap : SecWeak.Gap P.a P.b (-P.h)
  zero : P.cubic P.z=0
  wall : P.k=P.w
  slope : 0<P.z
  trace : 0≤P.d
  upper : P.d<2*P.z
  negative : P.first<0

theorem width_any (hg : SecWeak.Gap P.a P.b (-P.h)) (hv : P.cubic P.z=0) : 0<P.w := by
  have h := hg.pos (p:=(P.z,1)) (by simp)
  have he : SecWeak.D P.a P.b (-P.h) (P.z,1)=(1+P.z^2)*P.w := by
    unfold cubic at hv;unfold SecWeak.D w
    linear_combination -P.z*hv
  exact pos_of_mul_pos_right (he ▸ h) (by positivity)

theorem meeting (hg : SecWeak.Gap P.a P.b (-P.h)) (he : P.cubic P.z=0)
    (hk : P.k=P.w) (hz : 0<P.z) (hd : 0≤P.d) (hv : P.first<0) : P.Junction := by
  have hw:=width_any hg he
  have hm : 0<P.a+2*P.b-1 := by
    unfold k w at hk;unfold w at hw
    linarith only [hk,hw,mul_nonneg hd hz.le]
  refine ⟨hg,he,hk,hz,hd,?_,hv⟩
  by_contra! hn
  unfold k w at hk;unfold cubic at he
  have hh : P.h≤P.d := by
    linarith only [he,congrArg (·*P.z) hk,mul_le_mul_of_nonneg_right hn (sq_nonneg P.z)]
  unfold first SecWeak.ell at hv
  linarith only [hv,mul_le_mul_of_nonneg_left hh hm.le,hd,mul_nonneg hd hg.bpos.le]

theorem Valid.height_nonnegative (v : P.Valid) (h : ¬P.tail 0) (ht : P.z<t) : 0≤P.height t := by
  by_contra! hn
  apply h
  refine ⟨t,ht,?_⟩
  have he := P.diff 0 (P.height t) t
  have hz : (P.slice (P.height t)).poly t=0 := P.zero_at t
  rw [hz,sub_zero,sub_zero] at he
  exact he.trans_lt (mul_neg_of_neg_of_pos hn (by positivity))

theorem Pure.block (v : P.Pure) (h : ¬P.tail 0) :
    ∃ s,P.blockedAt s ∧ (P.along s).Junction ∧ P.height s<P.d := by
  let t:=P.d^2+P.a+1
  have hv:=v.1.loose
  have ht : P.z<t := v.1.bound.trans_lt (lt_add_one _)
  have hno : ¬∀ x∈Icc P.z t,P.openAt x := by
    intro he
    have hd := v.1.height_nonnegative h ht
    have hu := descending (fun x hx => he x (Ioo_subset_Icc_self hx))
      (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht
    rw [hv.height] at hu
    have hh : (P.along t).Valid := ⟨hv.gap,P.zero_at _,he _ (right_mem_Icc.mpr ht.le),v.1.pos.trans ht⟩
    have hb : t≤P.height t^2+P.a := hh.bound
    linarith only [show P.d^2+P.a<t from lt_add_one _,hb,pow_le_pow_left₀ hd hu.le 2]
  obtain ⟨s,_,he⟩ := hv.block hno
  have hd := v.1.height_nonnegative h he.1
  have hu := descending (fun x hx => he.2.2 x (Ioo_subset_Ico_self hx))
    (left_mem_Icc.mpr he.1.le) (right_mem_Icc.mpr he.1.le) he.1
  rw [hv.height] at hu
  have hf : (P.along s).first<P.first := by
    change SecWeak.ell P.a P.b P.h (P.height s)<SecWeak.ell P.a P.b P.h P.d
    unfold SecWeak.ell;linarith only [mul_lt_mul_of_pos_left hu
      (show 0<P.a+3*P.b by linarith only [hv.gap.1,hv.gap.bpos])]
  exact ⟨s,he,meeting (P:=P.along s) hv.gap (P.zero_at _) he.2.1 (v.1.pos.trans he.1) hd (hf.trans v.2.2),hu⟩

def Raised (P : Base) (f : Coeff) :=
  ∀ᶠ t in 𝓝[>] P.d, (P.lower t).Pure ∧ (P.lower t).Chosen f

theorem Pure.touch (v : P.Pure) (h : ¬P.tail 0) (hf : P.Chosen f) :
    ∃ Q : Base,Q.Junction ∧ Q.Raised f := by
  obtain ⟨s,hs,hq,hd⟩ := v.block h
  refine ⟨P.along s,hq,?_⟩
  filter_upwards [show ∀ᶠ t in 𝓝[>] (P.along s).d,t∈Ioo (P.height s) P.d from Ioo_mem_nhdsGT hd] with t ht
  obtain ⟨u,hu,hh⟩ := intermediate_value_Icc' hs.1.le P.cont_height.continuousOn
    (show t∈Icc (P.height s) (P.height P.z) from ⟨ht.1.le,ht.2.le.trans_eq v.1.loose.height.symm⟩)
  have he : u<s := hu.2.lt_of_ne (by rintro rfl;exact ht.1.ne hh)
  obtain ⟨h,hv,_⟩ := v.calm.rise hu.1 (fun _ hx => hs.2.2 _ ⟨hx.1,hx.2.trans_lt he⟩) hf
  have hl := h.1.valid (v.1.pos.trans_le hu.1)
  have hi : (P.along s).lower t=P.along u := by
    rw [←hh];exact hl.lift
  rw [hi];exact ⟨⟨hl,h.2⟩,hv⟩

end Chambers.Sct.Base
