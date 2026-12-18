import TieHigher261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Tie
open Chambers.Affine Chambers.Signs
variable {a : Spot} {u v w : Plane} {s : ℝ} {x y : sourceFields s equalCounts}

theorem Frame.nodes (h : Frame a u v w) (hi : ¬badInfinity a.1) (ht : angularTag a.1 = 3) :
    Tie.nodes a.1 := by
  intro q hq
  have he : (tint a q).1 = true := by
    rcases h.covers hi ht hq with h₁|h₁|h₁
    · rw [h₁.same,h.first.2.2]
    · rw [h₁.same,h.next.2.2]
    rw [h₁.same,h.last.2.2]
  simpa [tint] using he

theorem positive (h : shade a v np) : 0 < weight a.1 a.2 v := by
  simpa [tint,np] using congrArg Prod.snd h.2.2

def active (x : sourceFields s equalCounts) :=
  multi x ∧ angularTag x = 3 ∧ (nm,np,np) ∈ (key x).2

def rises (x : sourceFields s equalCounts) :=
  active x ∧ higher (x.val,0) true

theorem regular (x : sourceFields s equalCounts) : ¬badInfinity x.val :=
  fun h => no_event x.2.1 (.inr (.inl h))

theorem active.choice (h : active x) : higher (x.val,0) true ∨ higher (x.val,0) false := by
  have hh := h.2.2
  rw [key,ite_eq_left h.1] at hh
  obtain ⟨u,v,w,hu,hv,hw,ho,he⟩ := hh
  have hk := h.1.clean.2
  have hh' : Frame (x.val,0) u v w :=
    ⟨⟨hu,hk _ hu,congrArg Prod.fst he⟩,
     ⟨hv,hk _ hv,congrArg (fun t => t.2.1) he⟩,
     ⟨hw,hk _ hw,congrArg (fun t => t.2.2) he⟩,ho⟩
  have hbig : wide x 0 := by
    have ht : (sizes x 0).1 = (sizes x 0).2 := x.2.2.2.2.2.2
    unfold wide
    rw [←ht]
    exact h.1
  have hn := unequal x.2.1 hbig (hh'.nodes (regular x) h.2.1) hv hw
    (right_ne_zero_of_mul (left_ne_zero_of_mul ho.ne)) (mul_pos (positive hh'.next) (positive hh'.last))
  rcases lt_or_gt_of_ne hn with hz|hz
  · exact .inr ⟨_,_,_,hh',hz⟩
  exact .inl ⟨_,_,_,hh',hz⟩

theorem active.near (x : sourceFields s equalCounts) :
    ∀ᶠ y in 𝓝 x, active y ↔ active x := by
  filter_upwards [local_multi x,(continuous_subtype_val.tendsto x).eventually (Hopf.angular_persists (regular x)),
    (IsLocallyConstant.iff_eventually_eq _).mp Signs.constant x] with y h₁ h₂ h₃
  unfold active
  rw [h₁,h₂,h₃]

theorem constant : IsLocallyConstant (rises (s:=s)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro x
  by_cases h : active x
  · have hc : Continuous (fun y : sourceFields s equalCounts => (y.val,(0:Plane))) :=
      continuous_subtype_val.prodMk continuous_const
    rcases h.choice with ha|ha
    · filter_upwards [active.near x,(hc.tendsto x).eventually (ha.near (regular x))] with y hy he
      exact propext ⟨fun _ => ⟨h,ha⟩,fun _ => ⟨hy.mpr h,he⟩⟩
    filter_upwards [active.near x,(hc.tendsto x).eventually (ha.near (regular x))] with y hy he
    exact propext ⟨fun hu => (incompatible (x:=(y.val,0)) (regular y) (hy.mpr h).2.1 he hu.2).elim,
      fun hu => (incompatible (x:=(x.val,0)) (regular x) h.2.1 ha hu.2).elim⟩
  filter_upwards [active.near x] with y hy
  simp [rises,hy,h]

theorem invariant (h : ConnectedComponents.mk x = ConnectedComponents.mk y) : rises x ↔ rises y :=
  Iff.of_eq (constant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    (ConnectedComponents.coe_eq_coe'.mp h) mem_connectedComponent)

end Chambers.Tie
