import SctBase261

/-! Selecting the descending root of a monic cubic. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct
abbrev RawBase := Plane×Plane

namespace RawBase
variable (r : RawBase)
def embed (z : ℝ) : Base := (r,z)
def poly := (r.embed 0).cubic
def der (z : ℝ) := 3*z^2-2*r.2.2*z+1+r.1.2-r.1.1
def root (z : ℝ) := r.poly z=0 ∧ r.der z<0
open Classical in
def pick := if h : ∃ z, r.root z then h.choose else 0
def lift := r.embed r.pick

theorem lift_root (h : ∃ z, r.root z) : r.root r.pick := by
  rw [pick,dif_pos h];exact h.choose_spec
theorem deriv_poly (z : ℝ) : HasDerivAt r.poly (r.der z) z := by
  unfold poly Base.cubic
  apply (((((hasDerivAt_id' z).pow 3).sub (((hasDerivAt_id' z).pow 2).const_mul _)).add
    ((hasDerivAt_id' z).const_mul _)).add_const _).congr_deriv
  simp [der,embed,Base.d,Base.a,Base.b];ring

theorem test (z : ℝ) : (r.embed z).w-(r.embed z).k=r.der z := by
  unfold embed Base.w Base.k Base.z Base.d Base.b Base.a der;ring

variable {r} {x y z : ℝ}

theorem root.unique (h : r.root x) (k : r.root y) : x=y := by
  by_contra he
  have hz : (x-y)*(r.der x+r.der y-(x-y)^2)=0 := by
    obtain ⟨hx,_⟩ := h
    obtain ⟨hy,_⟩ := k
    unfold poly embed Base.cubic Base.d Base.a Base.b Base.h at hx hy
    unfold der
    linear_combination 2*hx-2*hy
  have hv := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr he)
  linarith only [hv,h.2,k.2,sq_nonneg (x-y)]

theorem root.picked (h : r.root z) : r.pick=z := (r.lift_root ⟨_,h⟩).unique h

theorem root.both (h : r.root z) :
    (∀ᶠ s in 𝓝[<] z, 0<r.poly s) ∧ (∀ᶠ s in 𝓝[>] z, r.poly s<0) := by
  have ht := eventually_nhdsWithin_sign_eq_of_deriv_pos
    (show 0<deriv (-r.poly) z by rw [(r.deriv_poly z).neg.deriv];exact neg_pos.mpr h.2)
    (show (-r.poly) z=0 by simp [h.1])
  constructor
  · filter_upwards [self_mem_nhdsWithin,ht.filter_mono nhdsWithin_le_nhds] with x hx he
    rw [sign_neg (sub_neg.mpr (show x<z from hx)),sign_eq_neg_one_iff] at he
    exact neg_neg_iff_pos.mp he
  filter_upwards [self_mem_nhdsWithin,ht.filter_mono nhdsWithin_le_nhds] with x hx he
  rw [sign_pos (sub_pos.mpr (show z<x from hx)),sign_eq_one_iff] at he
  exact neg_pos.mp he

theorem descend (h : x<y) (hl : 0<r.poly x) (hu : r.poly y<0) :
    ∃ z∈Ioo x y, r.root z := by
  have hc : Continuous r.poly := by unfold poly Base.cubic;fun_prop
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc' h.le hc.continuousOn ⟨hu.le,hl.le⟩
  have h₁ := hz.1.lt_of_ne fun e => hl.ne' (e.symm ▸ he)
  have h₂ := hz.2.lt_of_ne fun e => hu.ne (e ▸ he)
  let V := fun t => (t-z)^2+(3*z-r.2.2)*(t-z)+r.der z
  have hd (t : ℝ) : r.poly t=(t-z)*V t := by
    unfold poly embed Base.cubic Base.d Base.a Base.b Base.h at he ⊢
    unfold V der
    linear_combination he
  rw [hd] at hl hu
  have hl' := neg_of_mul_pos_right hl (sub_neg.mpr h₁).le
  have hu' := neg_of_mul_neg_right hu (sub_pos.mpr h₂).le
  refine ⟨z,⟨h₁,h₂⟩,he,?_⟩
  rcases le_total 0 (3*z-r.2.2) with hv|hv
  · unfold V at hu'
    linarith only [hu',mul_nonneg hv (sub_nonneg.mpr h₂.le),sq_nonneg (y-z)]
  unfold V at hl'
  linarith only [hl',mul_nonneg_of_nonpos_of_nonpos hv (sub_nonpos.mpr h₁.le),sq_nonneg (x-z)]

theorem root.cont (h : r.root z) : ContinuousAt pick r := by
  rw [ContinuousAt,h.picked]
  intro V hV
  obtain ⟨l,u,hu,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  obtain ⟨a,ha,hA⟩ := ((show ∀ᶠ x in 𝓝[<] z, x∈Ioo l z from Ioo_mem_nhdsLT hu.1).and h.both.1).exists
  obtain ⟨b,hb,hB⟩ := ((show ∀ᶠ x in 𝓝[>] z, x∈Ioo z u from Ioo_mem_nhdsGT hu.2).and h.both.2).exists
  have hc (t : ℝ) : Continuous (fun r : RawBase => r.poly t) := by
    unfold poly embed Base.cubic Base.d Base.a Base.b Base.h;fun_prop
  change ∀ᶠ r in 𝓝 r, r.pick∈V
  filter_upwards [(hc a).continuousAt.eventually_const_lt hA,(hc b).continuousAt.eventually_lt_const hB]
    with s h₁ h₂
  obtain ⟨z,hz,he⟩ := descend (ha.2.trans hb.1) h₁ h₂
  rw [he.picked]
  exact hi ⟨ha.1.trans hz.1,hz.2.trans hb.2⟩

theorem root.contLift (h : r.root z) : ContinuousAt lift r := continuousAt_id.prodMk h.cont
theorem root.valid (h : r.root z) (hz : 0<z) (hg : SecWeak.Gap r.1.1 r.1.2 (-r.2.1)) :
    r.lift.Valid := by
  rw [lift,h.picked]
  exact ⟨hg,h.1,sub_neg.mp ((r.test z).trans_lt h.2),hz⟩

end RawBase
namespace Base
variable {P : Base}

theorem Valid.root (h : P.Valid) : RawBase.root P.1 P.z :=
  ⟨h.zero,(RawBase.test _ _).symm.trans_lt (sub_neg.mpr h.middle)⟩

theorem Valid.lift (h : P.Valid) : RawBase.lift P.1=P := by
  rw [RawBase.lift,h.root.picked];rfl

end Base
end Chambers.Sct
