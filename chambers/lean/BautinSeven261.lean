import BautinContinuous261

/-! Exact count for the dynamically marked weak locus. The
weak locus itself is part of the discriminant. This result
counts its components, before removing external events. -/
open Set Function
noncomputable section
namespace Chambers.Bautin
open BautinBands (Row canonical canonicalBand sample sample_mem canonicalBand_iff)

def region (i : Row) : Set Mark := chart '' domain (canonicalBand i)

theorem region_iff (i : Row) (z : Mark) :
    z ∈ region i ↔ z ∈ Weak ∧ (data z).1 ∈ canonicalBand i := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hh : x ∈ domain canonical := ⟨((canonicalBand_iff _ _).1 hx.1).1,hx.2⟩
    obtain ⟨hm,he⟩ := chart_data hh
    exact ⟨hm,he.symm ▸ hx.1⟩
  rintro ⟨h₀,h₁⟩
  obtain ⟨hd,he⟩ := data_chart h₀
  exact ⟨_,⟨h₁,hd.2⟩,he⟩

theorem connected (i : Row) : IsPathConnected (region i) := by
  have ha := BautinBands.pathConnected_canonicalBand i
  have hx : IsPathConnected {x : Plane | x ≠ 0} := ⟨(1,0),by simp,fun _ h => Affine.join_plane h⟩
  have hr : IsPathConnected (univ : Set ℝ) := isPathConnected_univ
  have hk : IsPathConnected (Iio (0:ℝ)) := (convex_Iio (0:ℝ)).isPathConnected ⟨-1,by norm_num⟩
  have hw : IsPathConnected (Ioi (0:ℝ)) := (convex_Ioi (0:ℝ)).isPathConnected ⟨1,by norm_num⟩
  have hp : IsPathConnected (univ : Set Plane) := isPathConnected_univ
  have hd : IsPathConnected (domain (canonicalBand i)) := ha.prod (hx.prod (hr.prod (hk.prod (hw.prod hp))))
  exact hd.image' domain_cont

def lab (z : Weak) := BautinBands.row (BautinBands.T (data z).1.1 (data z).1.2) (data z).1.1

theorem belongs (z : Weak) (i : Row) : z.val ∈ region i ↔ lab z = i := by
  have hh := (data_chart z.property).1.1
  simp only [region_iff,canonicalBand_iff,z.property,hh,true_and,lab]

theorem separated {x y : Weak} (he : ConnectedComponents.mk x = ConnectedComponents.mk y) :
    lab x = lab y := by
  let g : Weak → Plane := fun z => (data z.val).1
  have hg : Continuous g := data_cont.domRestrict.fst
  have hm : IsPreconnected (g '' connectedComponent y) :=
    isPreconnected_connectedComponent.image _ hg.continuousOn
  have ha : g '' connectedComponent y ⊆ canonical := by
    rintro _ ⟨z,_,rfl⟩; exact (data_chart z.property).1.1
  have hc : g x ∈ connectedComponentIn canonical (g y) :=
    hm.subset_connectedComponentIn (mem_image_of_mem _ mem_connectedComponent) ha
      (mem_image_of_mem _ (ConnectedComponents.coe_eq_coe'.1 he))
  have hy : g y ∈ canonicalBand (lab y) := ((region_iff _ _).1 ((belongs y _).2 rfl)).2
  rw [(BautinBands.components hy).1] at hc
  exact ((canonicalBand_iff _ _).1 hc).2

theorem joined {x y : Weak} (h : lab x = lab y) : Joined x y := by
  have sub : region (lab y) ⊆ Weak := fun z hz => ((region_iff _ z).1 hz).1
  exact (((connected _).joinedIn _ ((belongs x _).2 h) _ ((belongs y _).2 rfl)).mono sub).joined_subtype

def representative (i : Row) : Weak :=
  ⟨(connected i).isConnected.1.choose,((region_iff _ _).1 (connected i).isConnected.1.choose_spec).1⟩

theorem representative_lab (i : Row) : lab (representative i) = i :=
  (belongs _ _).1 (connected i).isConnected.1.choose_spec

def components : ConnectedComponents Weak ≃ Row := (Equiv.ofBijective
    (fun i : Row => ConnectedComponents.mk (representative i)) (by
  constructor
  · intro i j he
    simpa only [representative_lab] using separated he
  intro c
  obtain ⟨z,rfl⟩ := ConnectedComponents.surjective_coe c
  exact ⟨lab z,mk_eq_of_joined (joined (representative_lab _))⟩)).symm

theorem seven : Cardinal.mk (ConnectedComponents Weak) = 7 := by
  rw [Cardinal.mk_congr components,Cardinal.mk_fintype,BautinBands.count]
  norm_num


theorem weak_only {z : Mark} (hz : z ∈ Weak) (q : Plane)
    (hv : vel z.1 q=0) (ht : tr z.1 q=0) : q=z.2 := by
  obtain ⟨hd,he⟩ := data_chart hz
  rw [←he] at hv ht ⊢
  generalize data z = y at hv ht hd ⊢
  rcases y with ⟨a,x,r,k,w,p⟩
  obtain ⟨ha,hx,_,hk,hw,_⟩ := hd
  change x ≠ 0 at hx
  change k < 0 at hk
  change 0 < w at hw
  dsimp only [chart] at hv ht ⊢
  let M := Affine.inv (mat r k)
  let Q := Affine.act (Affine.inv M) q - Affine.act (Affine.inv M) p
  have hs := build_spec (p:=p) (r:=r) (w:=w) (C:=mode a x) hk.ne
  have hf : vel (core w (mode a x)) Q = 0 := by
    simpa only [Q,M,sub_eq_add_neg,hv,Affine.act_zero] using hs.inverse.forward q
  have htr : tr (core w (mode a x)) Q = 0 := by
    simpa only [Q,M,sub_eq_add_neg,ht] using (hs.inverse.eigenvalues q).1
  let N := axisMatrix x w
  have h := normal_push a hx hw.ne'
  have h₁ : vel (F a) (Affine.act N Q) = 0 := by
    have hh := h.forward Q
    rw [add_zero,hf,Affine.act_zero,vel,smul_hom] at hh
    exact (smul_eq_zero.mp hh).resolve_left hw.ne'
  have h₂ : tr (F a) (Affine.act N Q) = 0 := by
    have hh := (h.eigenvalues Q).1
    rw [add_zero,htr,smul_tr] at hh
    exact (mul_eq_zero.mp hh).resolve_left hw.ne'
  have h₃ := only (left_ne_zero_of_mul ha.1.ne') h₁ h₂
  have he : Q=0 := by rw [←Affine.inv_act N Q h.nonsingular,h₃,Affine.act_zero]
  have he' : Affine.act (Affine.inv M) q = Affine.act (Affine.inv M) p := sub_eq_zero.mp he
  rw [←Affine.act_inv M q hs.nonsingular,he',Affine.act_inv M p hs.nonsingular]

end Chambers.Bautin
