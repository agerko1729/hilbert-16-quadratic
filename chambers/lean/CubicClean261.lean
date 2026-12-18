import CubicWitness261

open Set
noncomputable section
namespace Chambers.CubicWitness

def left := (3-Real.sqrt 7)/2
def right := (3+Real.sqrt 7)/2
def X := Double.point 11 2 left
def Y := Double.point 11 2 right

theorem lr : left < 2/11 ∧ 2 < right := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)
  have hn := Real.sqrt_nonneg 7
  constructor
  · unfold left; nlinarith
  unfold right; nlinarith

theorem fact (r : ℝ) : Double.poly 11 2 (-5) 28 r = -10*(r-left)*(r-right) := by
  unfold Double.poly left right
  linear_combination (-5/2) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)

theorem others : (X ∈ Zeros.saddles F ∧ 0 < tr F X) ∧
    (Y ∈ Zeros.saddles F ∧ 0 < tr F Y) ∧ X ≠ Y := by
  obtain ⟨h₁,h₂⟩ := lr
  have h : 11*left-2 < 0 := by linarith
  have h' : 0 < 11*right-2 := by linarith
  obtain ⟨hx,ht,hd⟩ := Double.root 11 2 (-5) 28 (r:=left) (by rw [fact]; simp) h.ne
  obtain ⟨hy,hu,he⟩ := Double.root 11 2 (-5) 28 (r:=right) (by rw [fact]; simp) h'.ne'
  refine ⟨⟨⟨hx,hd.trans_lt (div_neg_of_pos_of_neg (by linarith) h)⟩,
    ht.symm ▸ div_pos_of_neg_of_neg (by linarith) h⟩,
    ⟨⟨hy,he.trans_lt (div_neg_of_neg_of_pos (by linarith) h')⟩,
    hu.symm ▸ div_pos (by linarith) h'⟩,?_⟩
  intro e
  have he : 1/(11*left-2) = 1/(11*right-2) := congrArg Prod.snd e
  exact (div_neg_of_pos_of_neg zero_lt_one h).not_gt (he.symm ▸ one_div_pos.mpr h')

theorem cover {q : Plane} (h : vel F q = 0) : q = 0 ∨ q=(1,0) ∨ q=X ∨ q=Y := by
  rcases Double.solve _ _ _ _ _ h with he|he|⟨r,hr,_,rfl⟩
  · exact .inl he
  · exact .inr (.inl he)
  rw [fact] at hr
  simp only [mul_eq_zero,sub_eq_zero,neg_eq_zero,OfNat.ofNat_ne_zero,false_or] at hr
  rcases hr with rfl|rfl <;> simp [X,Y]

theorem at_origin : vel F 0 = 0 ∧ tr F 0 = 0 ∧ det F 0 = 1 := Double.origin _ _ _ _
theorem at_one : (1,0) ∈ Zeros.sources F ∧ 4*det F (1,0) ≤ tr F (1,0)^2 := by
  norm_num [Zeros.sources,zeros,F,Double.motion,Double.determinant,Double.trace]

theorem count : Zeros.saddles F = {X,Y} ∧ Zeros.sources F = {(1,0)} ∧ Zeros.sinks F = ∅ := by
  have h := others
  have hd := at_origin.2.2
  have hu := at_origin.2.1
  have hg := at_one.1
  refine ⟨?_,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨hx,ht⟩
      rcases cover hx with rfl|rfl|rfl|rfl
      · linarith
      · linarith [hg.2.1]
      all_goals simp
    rintro (rfl|rfl)
    · exact h.1.1
    exact h.2.1.1
  · ext x
    constructor
    · rintro ⟨hx,ht,hx'⟩
      rcases cover hx with rfl|rfl|rfl|rfl
      · linarith
      · simp
      · linarith [h.1.1.2]
      linarith [h.2.1.1.2]
    rintro rfl
    exact hg
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx,ht,hx'⟩
  rcases cover hx with rfl|rfl|rfl|rfl
  · linarith
  · linarith [hg.2.2]
  · linarith [h.1.1.2]
  linarith [h.2.1.1.2]

theorem lifted : Hopf.lifted F = (3,2,2,0) := by
  rw [Hopf.lifted,count.1,count.2.1,count.2.2,ncard_pair others.2.2]
  norm_num [angularTag,Binary.angularClass,Binary.delta,F,Double.secant]

theorem simple : SimpleZeros F := by
  intro p hp
  rcases cover hp with rfl|rfl|rfl|rfl
  · rw [at_origin.2.2]; norm_num
  · exact at_one.1.2.1.ne'
  · exact others.1.1.2.ne
  exact others.2.1.1.2.ne

theorem sole : Beam.sole F := by
  intro p hp hd
  have h : 0 < det F p := by nlinarith only [hd,sq_nonneg (tr F p)]
  rcases cover hp with rfl|rfl|rfl|rfl
  · rfl
  · exact (hd.not_ge at_one.2).elim
  · exact (h.not_gt others.1.1.2).elim
  exact (h.not_gt others.2.1.1.2).elim

theorem clean : Hopf.Clean F 0 := by
  have hi : ¬badInfinity F := by
    apply infinity_regular
    · exact (leading_polynomial _).2 (.inl (by norm_num [leadResultant,F,Double.secant,Binary.resultant]))
    · norm_num [delta,F,Double.secant,Binary.delta]
  have hl : leadingTag F ≠ 2 := by
    norm_num [F,leadingTag,Binary.leadingClass,Binary.resultant,Binary.orient,Double.secant]
  have hp : ∀ q ∈ Zeros.saddles F, 0 < tr F q := by
    rw [count.1]
    rintro _ (rfl|rfl)
    · exact others.1.2
    exact others.2.1.2
  have hd : 0 < det F 0 := by rw [at_origin.2.2]; norm_num
  have hc : Affine.CW F 0 := Affine.CW.of_focus (by rw [at_origin.2.1]; linarith)
    (by norm_num [F,Double.secant,Affine.jac])
  exact ⟨at_origin.1,hd,at_origin.2.1,simple,hi,test.no_circuit sole hi simple hl hp hd,
    fun _ _ h => test.no_orbit sole hc h,fun _ hv hd ht => sole _ hv (by rw [ht]; linarith)⟩

end Chambers.CubicWitness
