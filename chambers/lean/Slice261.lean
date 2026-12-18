import Marks261
import Residual261
import RootBranch261

/-! The direct linear normalization on marked centered families.
The obstruction to equality of components after normalization is
exactly the residual cyclic action on the normalized parameters.
We use local normalizers, so no global choice of angular root is made. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Affine

/-- A centered, trace-one family invariant under direct linear
changes. Applications may impose additional phase conditions. -/
structure MarkedFamily (H : Set Coeff) (σ : ℝ) : Prop where
  regular : H ⊆ U
  centered : ∀ f ∈ H, Centered f
  sign : ∀ f ∈ H, sigma f = σ
  closed_under : ∀ M, 0 < determinant M → MapsTo (change M 0) H H

def slice (H : Set Coeff) (σ : ℝ) := family σ ⁻¹' H

namespace MarkedFamily

variable {H : Set Coeff} {σ : ℝ} (F : MarkedFamily H σ)

def place (w : slice H σ) : H := ⟨family σ w,w.property⟩
theorem place_cont : Continuous (place (H := H) (σ := σ)) :=
  ((family_cont σ).comp continuous_subtype_val).subtype_mk _

/-- Change of linear frame fixing the origin. -/
def Match (x : H) (w : slice H σ) : Prop :=
  ∃ M : Matrix2, 0 < determinant M ∧ family σ w = change M 0 x

def chambers (x : H) : Set (ConnectedComponents (slice H σ)) :=
  {c | ∃ y, Match x y ∧ ConnectedComponents.mk y = c}

theorem match_id (w : slice H σ) : Match (place w) w :=
  ⟨Id2, id_pos, (change_id _).symm⟩

variable {M : Matrix2}
include F

theorem joined_in_family (hm : 0 < determinant M) (x : H) :
    JoinedIn H x.val (change M 0 x) := by
  let g := fun N => change N 0 x.val
  have hg : ContinuousOn g directMatrices := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact change_cont continuous_subtype_val continuous_const continuous_const
      (fun N : directMatrices => ne_of_gt N.2)
  have hs : g '' directMatrices ⊆ H := by
    rintro _ ⟨N,hN,rfl⟩
    exact F.closed_under N hN x.2
  simpa only [g,change_id] using ((join_matrix hm).map hg).mono hs

theorem match_join {x : H} {w : slice H σ} (h : Match x w) : Joined x (place w) := by
  obtain ⟨M,hm,he⟩ := h
  have hj := F.joined_in_family hm x
  rw [←he] at hj
  exact hj.joined_subtype

theorem match_of_frame (x : H) (M : Matrix2) (hm : 0 < determinant M)
    (ha : AngularNormal σ (change M 0 x)) :
    ∃ w : slice H σ, w.val = coords (change M 0 x) ∧ Match x w := by
  have h := F.closed_under M hm x.property
  have he := family_inverse (F.centered _ h) ha
  exact ⟨⟨_,show family σ _ ∈ H from he.symm ▸ h⟩,rfl,M,hm,he⟩

theorem has_match (x : H) : ∃ w : slice H σ, Match x w := by
  obtain ⟨M,hm,ha,_⟩ := normalize (F.regular x.property)
  rw [F.sign _ x.property] at ha
  obtain ⟨w,_,hw⟩ := F.match_of_frame x M hm ha
  exact ⟨w,hw⟩

theorem map_surjective : Surjective (place_cont (H := H) (σ := σ)).connectedComponentsMap := by
  intro c
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨w,hw⟩ := F.has_match x
  refine ⟨ConnectedComponents.mk w,?_⟩
  rw [Continuous.connectedComponentsMap_mk]
  exact (mk_eq_of_joined (F.match_join hw)).symm

theorem stable_spec (h : Stabilizes σ M) (w : slice H σ) :
    family σ (coords (change M 0 (family σ w))) = change M 0 (family σ w) :=
  family_inverse (F.centered _ (F.closed_under M h.direct w.property))
    (h.pushed (change_spec M 0 (family σ w) h.direct.ne') (family_spec σ w).2)

def actSlice (h : Stabilizes σ M) (w : slice H σ) : slice H σ :=
  ⟨coords (change M 0 (family σ w)),by
    change family σ _ ∈ H
    rw [F.stable_spec h w]
    exact F.closed_under M h.direct w.property⟩

theorem act_cont (h : Stabilizes σ M) : Continuous (F.actSlice h) := by
  have hc : Continuous (fun w : slice H σ => change M 0 (family σ w)) :=
    change_cont continuous_const continuous_const ((family_cont σ).comp continuous_subtype_val)
      (fun _ => h.direct.ne')
  exact (coords_cont.comp hc).subtype_mk _

/-- Moving by a residual symmetry preserves compatibility with the
original, unnormalized field. -/
theorem match_symmetry (h : Stabilizes σ M) {x : H} {w : slice H σ} (hw : Match x w) :
    Match x (F.actSlice h w) := by
  obtain ⟨N,hN,he⟩ := hw
  refine ⟨compose M N,by rw [det_comp]; exact mul_pos h.direct hN,?_⟩
  change family σ (coords (change M 0 (family σ w))) = _
  rw [F.stable_spec h,he, change_linear_comp hN.ne' h.direct.ne']

theorem match_diff {x : H} {w v : slice H σ} (hw : Match x w) (hv : Match x v) :
    ∃ M, ∃ h : Stabilizes σ M, F.actSlice h w = v := by
  obtain ⟨A,ha,ha'⟩ := hw
  obtain ⟨B,hb,hb'⟩ := hv
  let N := compose B (inv A)
  have hn : 0 < determinant N := by
    rw [show N = compose B (inv A) from rfl,det_comp]
    exact mul_pos hb (det_inv_pos ha)
  have he : change N 0 (family σ w) = family σ v := by
    unfold N
    rw [← change_linear_comp (inv_nondegenerate _ ha.ne') hb.ne',ha',
      linear_reverse ha.ne', hb']
  have hsym := (change_spec N 0 (family σ w) hn.ne').stabilizes hn
    (family_spec σ w).2 (he.symm ▸ (family_spec σ v).2)
  refine ⟨N,hsym,Subtype.ext ?_⟩
  change coords (change N 0 (family σ w)) = _
  rw [he,coords_family]

theorem chambers_subset {x y : H} {w v : slice H σ} (hx : Match x w) (hy : Match y v)
    (h : ConnectedComponents.mk w = ConnectedComponents.mk v) :
    chambers (σ := σ) x ⊆ chambers y := by
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨M,hm,rfl⟩ := F.match_diff hx hu
  refine ⟨F.actSlice hm v,F.match_symmetry hm hy,?_⟩
  have hh := congrArg (F.act_cont hm).connectedComponentsMap h.symm
  simpa only [Continuous.connectedComponentsMap_mk] using hh

variable [LocallyConnectedSpace (slice H σ)]

/-- The *set* of candidate normalized components is locally constant.
Individual choices of frame need not be globally continuous. -/
theorem chambers_constant : IsLocallyConstant (chambers (σ := σ) (H := H)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro x
  obtain ⟨M,hM,hgood⟩ := local_normalizer (F.regular x.2)
  have hm := hgood.self_of_nhds
  rw [F.sign _ x.2] at hm
  obtain ⟨w,hw,he⟩ := F.match_of_frame x (M x) hm.1 hm.2
  let A := fun y => coords (change (M y) 0 y)
  have hC : ContinuousAt A x.val :=
    coords_cont.continuousAt.comp (change_contAt hM continuousAt_const continuousAt_id hm.1.ne')
  obtain ⟨S,hS,hS'⟩ := isOpen_induced_iff.1 (isOpen_connectedComponent (x := w))
  have hwS : w.val ∈ S := by
    change w ∈ Subtype.val ⁻¹' S
    rw [hS']
    exact mem_connectedComponent
  change w.val = A x.val at hw
  have hnear : ∀ᶠ y in 𝓝 x.val, A y ∈ S := hC (hS.mem_nhds (hw ▸ hwS))
  filter_upwards [(continuous_subtype_val.tendsto x).eventually (hgood.and hnear)]
    with y hy
  obtain ⟨⟨hm,ha⟩,hy⟩ := hy
  rw [F.sign _ y.2] at ha
  obtain ⟨v,hv,he'⟩ := F.match_of_frame y (M y) hm ha
  have ht : v ∈ connectedComponent w := by
    rw [←hS']
    change v.val ∈ S
    rw [hv]
    exact hy
  have hh : ConnectedComponents.mk v = ConnectedComponents.mk w :=
    ConnectedComponents.coe_eq_coe'.2 ht
  exact Subset.antisymm (F.chambers_subset he' he hh) (F.chambers_subset he he' hh.symm)

theorem component_iff (w v : slice H σ) :
    ConnectedComponents.mk (place w) = ConnectedComponents.mk (place v) ↔
      ∃ M, ∃ h : Stabilizes σ M, ConnectedComponents.mk (F.actSlice h w) = ConnectedComponents.mk v := by
  constructor
  · intro h
    have he := F.chambers_constant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      (ConnectedComponents.coe_eq_coe'.1 h) mem_connectedComponent
    have hv : ConnectedComponents.mk v ∈ chambers (place w) :=
      he.symm ▸ (show ConnectedComponents.mk v ∈ chambers (place v) from ⟨v,match_id v,rfl⟩)
    obtain ⟨u,hu,he'⟩ := hv
    obtain ⟨M,hm,hh⟩ := F.match_diff (match_id w) hu
    exact ⟨M,hm,by rw [hh]; exact he'⟩
  · rintro ⟨M,hm,he⟩
    have hx := mk_eq_of_joined (F.match_join (F.match_symmetry hm (match_id w)))
    apply hx.trans
    have hh := congrArg (place_cont (H := H) (σ := σ)).connectedComponentsMap he
    simpa only [Continuous.connectedComponentsMap_mk] using hh

omit [LocallyConnectedSpace (slice H σ)] in
theorem act_id (w : slice H σ) : F.actSlice (stable_id σ) w = w := by
  apply Subtype.ext
  change coords (change Id2 0 (family σ w)) = _
  rw [change_id,coords_family]

theorem one_direction (hσ : σ = 1) :
    Bijective (place_cont (H := H) (σ := σ)).connectedComponentsMap := by
  refine ⟨?_,F.map_surjective⟩
  intro a b he
  obtain ⟨w,rfl⟩ := ConnectedComponents.surjective_coe a
  obtain ⟨v,rfl⟩ := ConnectedComponents.surjective_coe b
  rw [Continuous.connectedComponentsMap_mk,Continuous.connectedComponentsMap_mk] at he
  obtain ⟨M,h,he⟩ := (F.component_iff w v).1 he
  have hm := stable_plus.mp (hσ ▸ h)
  subst M
  rwa [F.act_id] at he

theorem three_directions (hσ : σ = -1) (w v : slice H σ) :
    ConnectedComponents.mk (place w) = ConnectedComponents.mk (place v) ↔
      ConnectedComponents.mk w = ConnectedComponents.mk v ∨
        ConnectedComponents.mk (F.actSlice (hσ.symm ▸ stable_right) w) = ConnectedComponents.mk v ∨
        ConnectedComponents.mk (F.actSlice (hσ.symm ▸ stable_left) w) = ConnectedComponents.mk v := by
  rw [F.component_iff]
  constructor
  · rintro ⟨M,h,he⟩
    rcases stable_minus.mp (hσ ▸ h) with rfl | rfl | rfl
    · left; rwa [F.act_id] at he
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr he)
  · rintro (h | h | h)
    · exact ⟨Id2, stable_id σ, by rw [F.act_id]; exact h⟩
    · exact ⟨shiftR, _, h⟩
    · exact ⟨shiftL, _, h⟩

end MarkedFamily
end Chambers.Affine
