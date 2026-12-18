/- Adapted from review/anc/ChamberBautinBandsPlane.lean
in the accompanying chamber development. -/
import BautinBands261
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Set
open scoped Topology
noncomputable section
namespace Chambers.BautinBands

/-- Coordinates for an open interval. The endpoints can vary continuously. -/
private def expand (u v x : ℝ) := Real.log ((x-u)/(v-x))
private def shrink (u v y : ℝ) := (u+v*Real.exp y)/(1+Real.exp y)

private theorem shrink_mem {u v : ℝ} (h : u<v) (y : ℝ) : shrink u v y ∈ Ioo u v := by
  have he : 0<1+Real.exp y := by positivity
  exact ⟨(lt_div_iff₀ he).mpr (by nlinarith only [mul_lt_mul_of_pos_right h (Real.exp_pos y)]),
    (div_lt_iff₀ he).mpr (by linarith only [h])⟩

private theorem inverses {u v x : ℝ} (hx : x ∈ Ioo u v) : shrink u v (expand u v x)=x := by
  have ha : 0<x-u := sub_pos.mpr hx.1
  have hb : 0<v-x := sub_pos.mpr hx.2
  have hc : 0<v-u := sub_pos.mpr (hx.1.trans hx.2)
  unfold shrink expand
  rw [Real.exp_log (div_pos ha hb)]
  field_simp
  ring

private theorem reverse {u v : ℝ} (h : u<v) (y : ℝ) : expand u v (shrink u v y)=y := by
  have he := (sub_pos.mpr (shrink_mem h y).2).ne'
  have hv : (shrink u v y-u)/(v-shrink u v y)=Real.exp y := by
    apply (div_eq_iff he).mpr
    unfold shrink
    field_simp
    ring
  rw [expand,hv,Real.log_exp]

private theorem expands {X : Type*} [TopologicalSpace X] {u v f : X→ℝ}
    (hu : Continuous u) (hv : Continuous v) (hf : Continuous f) (hm : ∀ x, f x∈Ioo (u x) (v x)) :
    Continuous (fun x => expand (u x) (v x) (f x)) :=
  ((hf.sub hu).div (hv.sub hf) (fun x => (sub_pos.mpr (hm x).2).ne')).log
    (fun x => (div_pos (sub_pos.mpr (hm x).1) (sub_pos.mpr (hm x).2)).ne')

private theorem shrinks {X : Type*} [TopologicalSpace X] {u v f : X→ℝ}
    (hu : Continuous u) (hv : Continuous v) (hf : Continuous f) :
    Continuous (fun x => shrink (u x) (v x) (f x)) := by
  unfold shrink
  fun_prop (disch := intro x; positivity)

private def finiteInterval (u v : ℝ) (h : u<v) : Ioo u v ≃ₜ ℝ where
  toFun x := expand u v x
  invFun y := ⟨shrink u v y,shrink_mem h y⟩
  left_inv x := Subtype.ext (inverses x.property)
  right_inv y := reverse h y
  continuous_toFun := expands continuous_const continuous_const continuous_subtype_val (fun x => x.property)
  continuous_invFun := (shrinks continuous_const continuous_const continuous_id).subtype_mk _

private def halfLine (u : ℝ) : Ioi u ≃ₜ ℝ where
  toFun x := Real.log (x-u)
  invFun y := ⟨Real.exp y+u,lt_add_of_pos_left u (Real.exp_pos y)⟩
  left_inv x := Subtype.ext (by dsimp; rw [Real.exp_log (sub_pos.mpr x.property),sub_add_cancel])
  right_inv y := by dsimp; rw [add_sub_cancel_right,Real.log_exp]
  continuous_toFun := (continuous_subtype_val.sub continuous_const).log
    (fun x => (sub_pos.mpr x.property).ne')
  continuous_invFun := (Real.continuous_exp.add continuous_const).subtype_mk _

def baseLine (i : Row) : base i ≃ₜ ℝ := by
  cases i <;> first | exact finiteInterval _ _ (by norm_num) | exact halfLine _

theorem endpoints (i : Row) : Continuous (bottom i) ∧ Continuous (top i) := by
  change Continuous (fun t => bottom i t) ∧ Continuous (fun t => top i t)
  cases i <;> simp only [bottom,top,l,r,A,F,J] <;> constructor <;> fun_prop

theorem open_band (i : Row) : IsOpen (band i) := by
  have hb : IsOpen (base i) := by cases i <;> first | exact isOpen_Ioo | exact isOpen_Ioi
  exact (hb.preimage continuous_fst).inter
    ((isOpen_lt ((endpoints i).1.comp continuous_fst) continuous_snd).inter
     (isOpen_lt continuous_snd ((endpoints i).2.comp continuous_fst)))

/-- Normalize the vertical coordinate by the two moving endpoints. -/
def asProduct (i : Row) : band i ≃ₜ (base i × ℝ) where
  toFun x := (⟨x.val.1,x.property.1⟩,expand (bottom i x.val.1) (top i x.val.1) x.val.2)
  invFun y := ⟨(y.1.val,shrink (bottom i y.1) (top i y.1) y.2),
    y.1.property,shrink_mem (width i y.1.property) y.2⟩
  left_inv x := Subtype.ext (Prod.ext rfl (inverses x.property.2))
  right_inv y := Prod.ext rfl (reverse (width i y.1.property) y.2)
  continuous_toFun := by
    have h : Continuous (fun x : band i => x.val.1) := continuous_subtype_val.fst
    exact (h.subtype_mk _).prodMk (expands ((endpoints i).1.comp h)
      ((endpoints i).2.comp h) continuous_subtype_val.snd (fun x => x.property.2))
  continuous_invFun := by
    have h : Continuous (fun y : base i × ℝ => y.1.val) := continuous_subtype_val.comp continuous_fst
    exact (h.prodMk (shrinks ((endpoints i).1.comp h) ((endpoints i).2.comp h) continuous_snd)).subtype_mk _

def bandPlane (i : Row) : band i ≃ₜ Plane :=
  (asProduct i).trans ((baseLine i).prodCongr (Homeomorph.refl ℝ))

theorem pathConnected_band (i : Row) : IsPathConnected (band i) :=
  isPathConnected_iff_pathConnectedSpace.mpr (bandPlane i).symm.pathConnectedSpace

theorem continuous_chart : Continuous chart := by
  unfold chart T
  fun_prop

theorem open_canonicalBand (i : Row) : IsOpen (canonicalBand i) :=
  (isOpen_lt continuous_const (continuous_snd.mul continuous_chart.fst)).inter
    ((open_band i).preimage continuous_chart)

private theorem lift_mem (i : Row) {x : Plane} (hx : x ∈ band i) : lift x ∈ canonicalBand i := by
  obtain ⟨he,hl⟩ := chart_lift ((band_iff i).mp hx).1
  exact ⟨hl.1,he.symm ▸ hx⟩

def bandChart (i : Row) : canonicalBand i ≃ₜ band i where
  toFun x := ⟨chart x,x.property.2⟩
  invFun y := ⟨lift y,lift_mem i y.property⟩
  left_inv x := Subtype.ext (lift_chart ((canonicalBand_iff _ _).mp x.property).1)
  right_inv y := Subtype.ext (chart_lift ((band_iff i).mp y.property).1).1
  continuous_toFun := (continuous_chart.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    have h : Continuous (fun x : band i => lift x.val) := by
      have hn (x : band i) : x.val.1^2 ≠ 0 := pow_ne_zero _ (base_range i x.property.1).2
      unfold lift
      fun_prop
    exact h.subtype_mk _

/-- Each algebraically admissible canonical band is homeomorphic to the plane. -/
def canonicalPlane (i : Row) : canonicalBand i ≃ₜ Plane :=
  (bandChart i).trans (bandPlane i)

theorem pathConnected_canonicalBand (i : Row) : IsPathConnected (canonicalBand i) :=
  isPathConnected_iff_pathConnectedSpace.mpr (canonicalPlane i).symm.pathConnectedSpace

/-- Distinct rows cannot join even in a connected subset of the
admissible locus. Both notions of component therefore give the bands. -/
theorem components {z : Plane} {i : Row} (hz : z ∈ canonicalBand i) :
    connectedComponentIn canonical z = canonicalBand i ∧ pathComponentIn canonical z = canonicalBand i := by
  let V := ⋃ (j : Row) (_ : j ≠ i), canonicalBand j
  have ho : IsOpen V := isOpen_iUnion fun j => isOpen_iUnion fun _ => open_canonicalBand j
  have hd : Disjoint (canonicalBand i) V := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨j,hj,hj'⟩ := mem_iUnion₂.mp hy
    exact Set.disjoint_left.mp (disjoint hj) hj'.2 hx.2
  have hs : canonical ⊆ canonicalBand i ∪ V := by
    intro x hx
    obtain ⟨j,hj,_⟩ := (canonical_classification x).mp hx
    by_cases h : j=i
    · exact .inl (h ▸ hj)
    exact .inr (mem_iUnion₂.mpr ⟨j,h,hj⟩)
  have hsub : canonicalBand i ⊆ canonical := fun t ht => ((canonicalBand_iff _ _).mp ht).1
  have hc (S : Set Plane) (hzc : z ∈ S) (hu : S ⊆ canonical) (hp : IsPreconnected S) :
      S ⊆ canonicalBand i :=
    hp.subset_left_of_subset_union (open_canonicalBand i) ho hd (hu.trans hs) ⟨z,hzc,hz⟩
  have hp := pathConnected_canonicalBand i
  have h₁ := hp.isConnected.2.subset_connectedComponentIn hz hsub
  have h₂ := hp.subset_pathComponentIn hz hsub
  exact ⟨Subset.antisymm (hc _ (h₁ hz) (connectedComponentIn_subset _ _) isPreconnected_connectedComponentIn) h₁,
    Subset.antisymm (hc _ (h₂ hz) pathComponentIn_subset (isPathConnected_pathComponentIn (hsub hz)).isConnected.2) h₂⟩

theorem component_counts :
    (connectedComponentIn canonical '' canonical).ncard = 7 ∧
      (pathComponentIn canonical '' canonical).ncard = 7 := by
  have hi : Function.Injective canonicalBand := by
    intro i j h
    obtain ⟨z,hz⟩ := (pathConnected_canonicalBand i).isConnected.1
    exact ((canonicalBand_iff _ i).mp hz).2.symm.trans ((canonicalBand_iff _ j).mp (h ▸ hz)).2
  have calc_count (c : Plane → Set Plane) (h : ∀ z i, z ∈ canonicalBand i → c z=canonicalBand i) :
      (c '' canonical).ncard=7 := by
    have he : c '' canonical=range canonicalBand := by
      apply Subset.antisymm
      · rintro _ ⟨z,hz,rfl⟩
        obtain ⟨i,hi',_⟩ := (canonical_classification z).mp hz
        exact ⟨i,(h z i hi').symm⟩
      rintro _ ⟨i,rfl⟩
      obtain ⟨z,hz⟩ := (pathConnected_canonicalBand i).isConnected.1
      exact ⟨z,((canonicalBand_iff _ _).mp hz).1,h z i hz⟩
    rw [he,ncard_range_of_injective hi,Nat.card_eq_fintype_card,count]
  exact ⟨calc_count _ fun _ _ h => (components h).1,calc_count _ fun _ _ h => (components h).2⟩

end Chambers.BautinBands

