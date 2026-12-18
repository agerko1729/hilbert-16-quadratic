import AffineCycle261

/-! Direct affine changes stay in the same regular chamber.
This constructs paths with no choice of an argument for a matrix column. -/
open Set Function
noncomputable section
namespace Chambers.Affine

theorem join_axis {p : Plane} (hp : p ≠ 0) {s : ℝ} (hs : s ≠ 0) (hpos : 0 ≤ p.2*s) :
    JoinedIn {v : Plane | v ≠ 0} p (0,s) := by
  let L : ℝ → Plane := fun t => (1-t) • p + t • (0,s)
  have hc : Continuous L := by unfold L; fun_prop
  apply JoinedIn.ofLine hc.continuousOn (by simp [L]) (by simp [L])
  rintro _ ⟨t,ht,rfl⟩
  rcases eq_or_lt_of_le ht.1 with h | h
  · change L t ≠ 0
    simpa only [←h,L,sub_zero,zero_smul,one_smul,add_zero] using hp
  intro he
  have h₂ := congrArg (fun v : Plane => v.2 * s) he
  change ((1-t)*p.2 + t*s)*s = 0*s at h₂
  linarith only [h₂,mul_nonneg (sub_nonneg.2 ht.2) hpos,mul_pos h (sq_pos_of_ne_zero hs)]

theorem join_plane {p : Plane} (hp : p ≠ 0) : JoinedIn {v : Plane | v ≠ 0} (1,0) p := by
  obtain ⟨s,hs,hs'⟩ : ∃ s : ℝ, s ≠ 0 ∧ 0 ≤ p.2*s := by
    rcases le_total 0 p.2 with h | h
    · exact ⟨1,one_ne_zero,by simpa using h⟩
    · exact ⟨-1,by norm_num,by simpa using h⟩
  exact (join_axis (by simp) hs (by simp)).trans (join_axis hp hs hs').symm

def directMatrices : Set Matrix2 := {M | 0 < determinant M}

/-- Rotate and dilate the first column, then vary the second column
inside the open half-plane on its positive side. -/
theorem join_matrix {M : Matrix2} (hm : 0 < determinant M) :
    JoinedIn directMatrices Id2 M := by
  have hp : M.1 ≠ 0 := by
    intro he
    simp [determinant,wedge,he] at hm
  let H : Plane → Matrix2 := fun p => (p,perp p)
  have hH : Continuous H := by unfold H perp; fun_prop
  have hi : H (1,0) = Id2 := by simp [H,Id2,perp]
  have sub : H '' {v : Plane | v ≠ 0} ⊆ directMatrices := by
    rintro _ ⟨q,hq,rfl⟩
    change 0 < wedge q (perp q)
    rw [wedge_perp]
    exact sq_pos hq
  have fst : JoinedIn directMatrices Id2 (H M.1) := by
    rw [←hi]
    exact ((join_plane hp).map hH.continuousOn).mono sub
  apply fst.trans
  let L : ℝ → Matrix2 := fun t => (M.1,(1-t) • perp M.1 + t • M.2)
  have hL : Continuous L := by unfold L; fun_prop
  apply JoinedIn.ofLine hL.continuousOn (by simp [L,H]) (by simp [L])
  rintro _ ⟨t,ht,rfl⟩
  have he : determinant (L t) = (1-t)*sq M.1 + t*determinant M := by
    simp [determinant,wedge,L,perp,sq]
    ring
  change 0 < determinant (L t)
  rw [he]
  rcases eq_or_lt_of_le ht.1 with h | h
  · simpa [←h] using sq_pos hp
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (sq_pos hp).le)
      (mul_pos h hm)

theorem joined_change {M : Matrix2} (hm : 0 < determinant M) (u : Plane)
    {f : Coeff} (hf : f ∈ U) : JoinedIn U f (change M u f) := by
  let S : Set (Matrix2 × Plane) := directMatrices ×ˢ univ
  have hu : JoinedIn (univ : Set Plane) 0 u := by
    let L : ℝ → Plane := fun t => t • u
    have hl : Continuous L := by unfold L; fun_prop
    exact JoinedIn.ofLine hl.continuousOn (by simp [L]) (by simp [L]) (subset_univ _)
  have hm' : JoinedIn S (Id2,0) (M,u) := (join_matrix hm).prod hu
  let F : Matrix2 × Plane → Coeff := fun p => change p.1 p.2 f
  have hF : ContinuousOn F S := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact change_cont continuous_subtype_val.fst continuous_subtype_val.snd continuous_const
      (fun p : S => ne_of_gt p.2.1)
  have incl : F '' S ⊆ U := by
    rintro _ ⟨p,hp,rfl⟩
    exact (change_U (ne_of_gt hp.1) _).2 hf
  have hj := (hm'.map hF).mono incl
  simpa only [F,change_id] using hj

theorem Pushes.joined {M : Matrix2} {u : Plane} {f g : Coeff}
    (h : Pushes M u f g) (hm : 0 < determinant M) (hf : f ∈ U) : JoinedIn U f g := by
  rw [h.unique (change_spec M u f hm.ne')]
  exact joined_change hm u hf

end Chambers.Affine
