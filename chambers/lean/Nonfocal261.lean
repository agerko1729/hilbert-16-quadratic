import Clear261
import TwoSaddles261
import Config261
import Node261

/-! Openness is proved using persistence of the finite equilibria and a
strict barrier in the repeated-eigenvalue case. This deals with the
closure in the definition of the cycle discriminant. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Collar

variable {f : Coeff} {p v : Plane}

theorem Clear.hyper (hf : Clear f) : ¬ badFinite f := by
  rintro ⟨p,hp,h|h⟩
  · rcases hf p hp with hd|hd
    · exact hd.ne h
    exact hd.1.ne' h
  exact ((hf p hp).resolve_left h.1.le.not_gt).2.1 h.2

theorem Clear.simple (hf : Clear f) : SimpleZeros f :=
  fun p hp he => hf.hyper ⟨p,hp,.inl he⟩

theorem continuous_radius : Continuous (fun z : Coeff × Plane => radius z.1 z.2) := by
  unfold radius
  apply Continuous.div
  · unfold det tr; fun_prop
  · unfold C det mass Affine.adj Affine.sq Affine.jac size
    fun_prop
  intro z
  exact (add_pos_of_pos_of_nonneg zero_lt_one (c_nonneg _ _)).ne'

theorem Strong.persists (h : Strong f p v) :
    ∀ᶠ z : Coeff × Plane in 𝓝 (f,p), Strong z.1 z.2 v := by
  have h₁ : Continuous (fun z : Coeff × Plane => ang z.1 v) := by unfold ang hom; fun_prop
  have h₂ : Continuous (fun z : Coeff × Plane => rotation z.1 z.2 v) := by
    unfold rotation Affine.jac Affine.act Affine.wedge
    fun_prop
  have h₃ : Continuous (fun z : Coeff × Plane => energy z.1 z.2 v) := by
    unfold energy metric Affine.act dot det Affine.adj Affine.jac
    fun_prop
  exact (continuousAt_const.eventually_lt h₁.continuousAt h.1).and
    (((h₂.pow 2).mul h₃).continuousAt.eventually_lt
      ((h₁.pow 2).mul continuous_radius).continuousAt h.2)

theorem Permitted.persists (h : Permitted f p) :
    ∀ᶠ z : Coeff × Plane in 𝓝 (f,p), Permitted z.1 z.2 := by
  rcases h with h|⟨v,h⟩
  · have hc : Continuous (fun z : Coeff × Plane => 4*det z.1 z.2) :=
      continuous_const.mul Zeros.det_continuous
    exact (hc.continuousAt.eventually_lt (Zeros.tr_continuous.pow 2).continuousAt h).mono
      fun _ hz => .inl hz
  exact h.persists.mono fun _ hz => .inr ⟨v,hz⟩

theorem Clear.persists (h : Clear f) (hl : LeadingRegular f) : ∀ᶠ g in 𝓝 f, Clear g := by
  obtain ⟨b,hb,hbij⟩ := Zeros.exists_bijections hl h.simple
  let good := fun g q => det g q < 0 ∨ (0 < det g q ∧ tr g q ≠ 0 ∧ Permitted g q)
  have hg : ∀ᶠ g in 𝓝 f, ∀ p ∈ zeros f, good g (b p g) := by
    apply (Zeros.finite hl h.simple).eventually_all.mpr
    intro p hp
    have ht : Tendsto (fun g => (g,b p g)) (𝓝 f) (𝓝 (f,p)) := by
      simpa [(hb p hp).start] using (continuousAt_id.prodMk (hb p hp).continuous).tendsto
    have hd := Zeros.det_continuous.continuousAt (x:=(f,p))
    have he : ∀ᶠ z : Coeff × Plane in 𝓝 (f,p), good z.1 z.2 := by
      rcases h p hp with hv|⟨hv,htr,ha⟩
      · exact (hd.eventually_lt continuousAt_const hv).mono fun _ h => .inl h
      exact ((continuousAt_const.eventually_lt hd hv).and
        ((Zeros.tr_continuous.continuousAt.eventually_ne htr).and ha.persists)).mono
          fun _ h => .inr h
    exact ht.eventually he
  filter_upwards [hg,hbij] with g h₁ h₂
  intro q hq
  obtain ⟨p,hp,rfl⟩ := h₂.surjOn hq
  exact h₁ _ hp

theorem Clear.no_circuit (h : Clear f) (hi : ¬badInfinity f) (hl : leadingTag f ≠ 2) :
    ¬ circuit f := by
  intro hc
  obtain ⟨N⟩ := network_of_circuit hc
  have hw := N.interior hi hl
  by_cases he : ∃ p, vel f p = 0 ∧ 0 < det f p
  · obtain ⟨p,hp,hd⟩ := he
    exact h.not_interior hp hd N hw
  have hneg : ∀ p, vel f p = 0 → det f p < 0 :=
    fun p hp => (h _ hp).resolve_right (fun h => he ⟨p,hp,h.1⟩)
  have hs : Zeros.saddles f = zeros f := by
    ext p
    exact ⟨And.left,fun h => ⟨h,hneg _ h⟩⟩
  have hr := ((infinity_regular_iff _).mp hi).1
  obtain ⟨_,hn⟩ := Zeros.index_sum hr h.simple
  rw [hs] at hn
  obtain ⟨a,ha⟩ := N.inhabit
  have hp : (zeros f).Nonempty := ⟨affine a,((N.chart hw).knot _ ha).1⟩
  have ht : 0 < (zeros f).ncard := (Set.ncard_pos (Zeros.finite hr h.simple)).mpr hp
  have hcase := leadingTag_cases f
  have hd : leadingTag f = -2 := by omega
  exact no_event (two_saddles_regular hi hneg hd) (.inr (.inr (.inr hc)))

theorem Clear.regular (h : Clear f) (hi : ¬badInfinity f) (hl : leadingTag f ≠ 2) :
    f ∈ U := by
  obtain ⟨hr,hd⟩ := (infinity_regular_iff f).mp hi
  apply mem_of_eventually
  filter_upwards [h.persists hr,Zeros.leading_persists hr,continuous_delta.continuousAt.eventually_ne hd]
    with g h₁ h₂ h₃
  have hi := infinity_regular h₂.1 h₃
  rintro (hf|hf|⟨z,T,hz,_⟩|hc)
  · exact h₁.hyper hf
  · exact hi hf
  · exact h₁.no_orbit hz
  exact h₁.no_circuit hi (h₂.2.trans_ne hl) hc

end Chambers.Collar

namespace Chambers

def Nonfocal (f : Coeff) : Prop := ∀ p, vel f p = 0 → 4*det f p ≤ tr f p^2

theorem Nonfocal.clear {f : Coeff} (hn : Nonfocal f) (hi : ¬badInfinity f)
    (hs : SimpleZeros f) : Collar.Clear f := by
  intro p hp
  rcases lt_or_gt_of_ne (hs p hp) with h|h
  · exact .inl h
  have hd := hn p hp
  have ht : tr f p ≠ 0 := by intro he; rw [he] at hd; linarith only [hd,h]
  refine .inr ⟨h,ht,?_⟩
  rcases hd.lt_or_eq with he|he
  · exact .inl he
  exact .inr (Collar.repeated hi h he)

theorem Nonfocal.regular_nonpositive {f : Coeff} (hn : Nonfocal f) (hi : ¬badInfinity f)
    (hs : SimpleZeros f) (hl : leadingTag f ≠ 2) : f ∈ U :=
  (hn.clear hi hs).regular hi hl

theorem Node.At.nonfocal {f : Coeff} {p : Plane} (hn : Node.At f p) : Nonfocal f := by
  intro q hq
  by_cases he : q = p
  · subst q; exact hn.2.2.2.1
  exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hn.2.2.2.2 q hq he).le).trans
    (sq_nonneg _)

theorem Node.locus_regular {t : ℤ} {n : ℕ} : Node.Locus t n ⊆ U := by
  rintro f ⟨hi,_,_,p,hn⟩
  have ht := hn.count ((infinity_regular_iff f).mp hi).1
  exact hn.nonfocal.regular_nonpositive hi hn.simple (by omega)

end Chambers