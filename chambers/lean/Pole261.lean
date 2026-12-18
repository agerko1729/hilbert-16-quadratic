import Axes261

/-! In positive leading degree a pole for angular projection can be
chosen so that no invariant line through it contains a saddle. -/
open Set Filter
noncomputable section
namespace Chambers.Axes
open Chambers.Affine
variable {f : Coeff} {p a v : Plane}

def Eligible (f : Coeff) (p : Plane) : Prop :=
  ∀ v : Plane, v ≠ 0 → (∀ t : ℝ, wedge v (vel f (p+t • v)) = 0) → Network.Free f p v

theorem shares {v : Plane} (hv : v ≠ 0)
    (he : ∀ t : ℝ, wedge v (vel f (p+t • v)) = 0) (ha : vel f a = 0)
    (hh : wedge v (a-p) = 0) : Collar.rotation f a (p-a) = 0 := by
  obtain ⟨k,hk⟩ := Equator.proportional hv hh
  have hl (t : ℝ) : wedge v (vel f (a+t • v)) = 0 := by
    have ha' : a+t • v = p+(k+t) • v := by rw [add_smul,←hk]; abel
    rw [ha',he]
  have ht := hl 1
  have ht' := hl (-1)
  rw [Collar.sweep ha] at ht ht'
  have hi : Collar.rotation f a v = 0 := by linarith only [ht,ht']
  rw [show p-a = (-k) • v by rw [neg_smul,←hk]; abel]
  unfold Collar.rotation at *
  rw [act_scale]
  simp only [wedge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at *
  linear_combination k^2*hi

theorem sparse (hi : LeadingRegular f) (hs : SimpleZeros f) (hl : leadingTag f = 2) :
    (Zeros.saddles f).Subsingleton := by
  have hf : (Zeros.saddles f).Finite := (Zeros.finite hi hs).subset (fun _ h => h.1)
  have ht := Zeros.index_sum hi hs
  exact (ncard_le_one hf).mp (by omega)

theorem choose (hi : LeadingRegular f) (hs : SimpleZeros f) (hl : leadingTag f = 2) :
    ∃ p, vel f p = 0 ∧ 0 < det f p ∧ Eligible f p := by
  have hcount := Zeros.index_sum hi hs
  have hf := Zeros.finite hi hs
  have ht : 0 < (zeros f).ncard := by omega
  by_cases he : (Zeros.saddles f).Nonempty
  swap
  · obtain ⟨p,hp⟩ := (ncard_pos hf).mp ht
    refine ⟨p,hp,?_,fun _ _ _ a ha hd => (he ⟨a,ha,hd⟩).elim⟩
    exact (lt_or_gt_of_ne (hs p hp)).resolve_left fun h => he ⟨p,hp,h⟩
  obtain ⟨a,ha⟩ := he
  have hu : 0 < (Zeros.saddles f).ncard :=
    (ncard_pos (hf.subset (fun _ h => h.1))).mpr ⟨a,ha⟩
  have hn : 4*det f a < tr f a^2 := by nlinarith only [ha.2,sq_nonneg (tr f a)]
  obtain ⟨u,v,hw,_,_,hm⟩ := pair_zero hn
  let K := fun v : Plane => {q | vel f q = 0 ∧ q ≠ a ∧ wedge v (q-a) = 0}
  have hk (v : Plane) (hv : v ≠ 0) : (K v).ncard ≤ 1 :=
    (ncard_le_one (hf.subset (fun _ h => h.1))).mpr (at_most_one ha.1 ha.2.ne hv)
  have hf' (v : Plane) : (K v).Finite := hf.subset (fun _ h => h.1)
  have hh : ¬ zeros f ⊆ insert a (K u ∪ K v) := by
    intro he
    have ht' := ncard_le_ncard he (((hf' u).union (hf' v)).insert a)
    have hj := ncard_insert_le a (K u ∪ K v)
    have hl' := ncard_union_le (K u) (K v)
    have h₁ := hk u (wedge_ne_left hw)
    have h₂ := hk v (wedge_ne_right hw)
    omega
  obtain ⟨p,hp,hp'⟩ := Set.not_subset.mp hh
  have hne : p ≠ a := fun he => hp' (.inl he)
  have hd := (lt_or_gt_of_ne (hs p hp)).resolve_left fun hd => hne (sparse hi hs hl ⟨hp,hd⟩ ha)
  refine ⟨p,hp,hd,?_⟩
  intro w hw' he b hb hb' hl'
  have he' := sparse hi hs hl ⟨hb,hb'⟩ ha
  subst b
  rcases hm _ (shares hw' he ha.1 hl') with h|h
  · exact hp' (.inr (.inl ⟨hp,hne,h⟩))
  exact hp' (.inr (.inr ⟨hp,hne,h⟩))

theorem free_eigen (hs : (Zeros.saddles f).Subsingleton)
    (hd : 0 < det f p) (hr : 4*det f p < tr f p^2) :
    ∃ v, v ≠ 0 ∧ Collar.rotation f p v = 0 ∧ Network.Free f p v := by
  obtain ⟨u,v,hn,hu,hv,_⟩ := pair_zero hr
  by_cases he : Network.Free f p u
  · exact ⟨u,wedge_ne_left hn,hu,he⟩
  unfold Network.Free at he
  push Not at he
  obtain ⟨a,ha,ha',hw⟩ := he
  have hp : a ≠ p := by rintro rfl; exact hd.not_gt ha'
  refine ⟨v,wedge_ne_right hn,hv,?_⟩
  intro b hb hb'
  have h := hs ⟨hb,hb'⟩ ⟨ha,ha'⟩
  subst b
  exact (different hn (sub_ne_zero.mpr hp)).resolve_left fun he => he hw

theorem local_cut (N : Network f) (hs : (Zeros.saddles f).Subsingleton)
    (hp : vel f p = 0) (hn : 0 < det f p) (ht : tr f p ≠ 0) (hr : Collar.Permitted f p) :
    ∃ v, N.Sided (Network.line p v) := by
  rcases hr with ha|⟨v,hv⟩
  · obtain ⟨v,hv,hw,hs⟩ := free_eigen hs hn ha
    by_cases h' : ang f v = 0
    · refine ⟨v,N.invariant_cut hp hn hv ?_ hs⟩
      intro t
      simp only [Collar.sweep hp,hw,h',mul_zero,add_zero]
    obtain ⟨w,hw'⟩ := Collar.strong_orient (v:=v) hn (by
      simpa [hw] using mul_pos (sq_pos_of_ne_zero h') (Collar.radius_pos hn ht))
    exact ⟨w,N.strong_cut hp hn hw'⟩
  exact ⟨v,N.strong_cut hp hn hv⟩

theorem cut (N : Network f) (hs : (Zeros.saddles f).Subsingleton)
    (h : Collar.Clear f) (hp : vel f p = 0) (hd : 0 ≤ det f p) :
    ∃ v, N.Sided (Network.line p v) := by
  obtain ⟨hn,ht,hr⟩ := (h _ hp).resolve_left hd.not_gt
  exact local_cut N hs hp hn ht hr

end Chambers.Axes