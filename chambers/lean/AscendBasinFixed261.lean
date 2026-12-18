import AscendBasinCrack261
import AscendBasinTight261

/-! Discreteness persists through the passive fold.
All affine degeneracies are strictly below the pole. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Limit

theorem affine_finite_fixed {f : Coeff} (hs : (zeros f).Finite) (hi : ¬badInfinity f) : (fixed f).Finite := by
  obtain ⟨_,hd⟩ := (infinity_regular_iff f).mp hi
  have hf' := hs.image Lift.up
  have hd' := (finite_of_encard_eq_coe (count_dirs hd)).biUnion
    (fun s _ => finite_pair (rep s))
  refine (hf'.union hd').subset ?_
  rintro z ⟨hm,hz⟩
  rcases eq_or_lt_of_le hm.2 with h|h
  · right
    have he : z = (z.1,0) := Prod.ext rfl h.symm
    have hp : z.1.1^2 + z.1.2^2 = 1 := by simpa [← h] using hm.1
    rw [he] at hz
    obtain ⟨hn,hr⟩ := boundary_zero hp hz
    obtain ⟨s,t,ht,hh⟩ := has_rep _ hn
    rw [hh,ang_scale] at hr
    have hd'' : s ∈ dirs f := (mul_eq_zero.mp hr).resolve_left (pow_ne_zero _ ht)
    exact mem_iUnion₂.mpr ⟨s,hd'',hm,t,Prod.ext hh h.symm⟩
  · exact .inl ⟨_,(finite_zero h.ne' hz).2,Lift.up_affine hm h⟩

end Chambers.Limit
namespace Chambers.Ascend.Basin
open FourCycles (Params)
open Bautin (model)

private theorem isolated {f : Coeff} {p : Plane} (hp : p∈zeros f) (h : det f p≠0) :
    ∃ W,IsOpen W ∧ W∩zeros f={p} := by
  obtain ⟨b,hb⟩ := Zeros.branch_exists hp h
  obtain ⟨V,hV,W,hW,hVW⟩ := mem_nhds_prod_iff.mp hb.unique
  refine ⟨interior W,isOpen_interior,?_⟩
  apply Subset.antisymm
  · rintro q ⟨hq,h0⟩
    have he := hVW (show (f,q) ∈ V ×ˢ W from ⟨mem_of_mem_nhds hV,interior_subset hq⟩) h0
    exact mem_singleton_iff.mpr (he.symm.trans hb.start)
  · exact singleton_subset_iff.mpr ⟨mem_interior_iff_mem_nhds.mpr hW,hp⟩

variable {p : Params} {m a : Plane}
theorem Area.simple_up (h : Area p) (hm : p.field.eval m=0) (hy : 0<m.2) (hd : 0<p.field.det m)
    (ha : vel (model p) a=0) (hh : 0≤a.2) : det (model p) a≠0 := by
  rw [←field_det,model_field,ne_eq]
  intro he
  have he' := (evalu p a).trans ha
  have hv : 0<a.2 := hh.lt_of_ne (axis_zero h he').1.symm
  have hx := h.same he' hm hv hy he.ge hd.le
  exact hd.ne' (hx ▸ he)

theorem Area.sole_strip (h : Area p) {v : ℝ} (g : Crash p v)
    (ha : vel (model p) a=0) (hx : a.2∈Ioo (-1) 0) : a=(p.xNull (-v),-v) := by
  obtain ⟨_,hp,he,_,_⟩ := axis_zero h ((evalu p a).trans ha)
  have hv : -a.2=v := by
    by_contra hn
    have hu := g.only h ⟨(neg_pos.mpr hx.2).le,by linarith only [hx.1]⟩ hn
    rw [well_val p (neg_pos.mpr hx.2),neg_neg,he,mul_zero] at hu
    exact hu.false
  have hi : a.2= -v := neg_eq_iff_eq_neg.mp hv
  exact Prod.ext (hp.trans (congrArg p.xNull hi)) hi

theorem Area.fixed (h : Area p) (hm : p.field.eval m=0) (hy : 0<m.2) (hd : 0<p.field.det m) :
    (Limit.fixed (model p)).Finite := by
  apply Limit.affine_finite_fixed _ h.infinity
  apply (Zeros.compact (leading_of_good_infinity h.infinity)).finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro a ha
  by_cases h' : det (model p) a≠0
  · exact isolated ha h'
  push Not at h'
  obtain ⟨v,g⟩ := h.crash hm hy hd (fun e => e a ha h')
  have hneg : a.2<0 := lt_of_not_ge (fun e => h.simple_up hm hy hd ha e h')
  have hleft : -1<a.2 := by
    by_contra! hu
    obtain ⟨_,_,hr,hdet,_⟩ := axis_zero h ((evalu _ _).trans ha)
    rw [←field_det,model_field,hdet] at h'
    have hs := (mul_eq_zero.mp h').resolve_left (neg_pos.mpr hneg).ne'
    have hl : 1≤ -a.2 := by linarith only [hu]
    rcases le_or_gt 0 p.C with hc|hc
    · have hh := h.left_slope hc hl
      rw [neg_neg,hs] at hh;exact hh.false
    have hh := h.left_zero hc hl (by simpa using hr)
    rw [neg_neg,hs] at hh;exact hh.false
  let S : Set Plane := Prod.snd ⁻¹' Ioo (-1) 0
  have hv : a∈S := ⟨hleft,hneg⟩
  refine ⟨S,isOpen_Ioo.preimage continuous_snd,Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hv,ha⟩)⟩
  rintro b ⟨hb,he⟩
  exact mem_singleton_iff.mpr ((h.sole_strip g he hb).trans (h.sole_strip g ha hv).symm)

end Chambers.Ascend.Basin