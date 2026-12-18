import WallTest261

open Filter Set Function
open scoped Topology
noncomputable section
namespace Chambers.Wall
open Chambers.Affine Chambers.Sector
variable {s : ℝ} {Q : ℕ∞ × ℕ∞ → Prop} {f : Coeff} {m : Plane}

def mark (i : Bool) (x : sourceFields s Q) : Prop :=
  (Zeros.saddles x).ncard = 2 ∧ detects (test i) x 0

theorem local_test (i : Bool) (x : sourceFields s Q) (he : (Zeros.saddles x).ncard = 2) :
    ∀ᶠ y in 𝓝 x, detects (test i) y.val 0 ↔ detects (test i) x.val 0 := by
  obtain ⟨u,v,hne,hu⟩ := Set.ncard_eq_two.mp he
  have ha : u ∈ Zeros.saddles x := by rw [hu]; simp
  have hb : v ∈ Zeros.saddles x := by rw [hu]; simp
  obtain ⟨hf,_,⟨hz,ht⟩,hc,ho,_⟩ := x.2
  have h₀ : 0 ∈ Zeros.sources x :=
    ⟨hz,by nlinarith only [(occupied_focus ho).2,sq_nonneg (tr x 0)],by rw [ht]; norm_num⟩
  have hi : ¬badInfinity x := fun h => no_event hf (.inr (.inl h))
  have hg := simple_of_mem hf
  have hw (a : Plane) (ha' : a ∈ zeros x) (b : Plane) (_hb' : b ∈ zeros x) (hn : a ≠ 0) (_ : b ≠ 0) :
      ∀ᶠ w in 𝓝 ((x.val,0,a,b):Pairing), test i w ↔ test i (x.val,0,a,b) := by
    apply stable_at i hi (hg _ ha') (trace_ne_zero hf a ha')
    intro hh
    have h₁ : a ∈ Zeros.sources x := ⟨ha',hh⟩
    cases i
    · simpa only [stable,Bool.false_eq_true,↓reduceIte,image,sub_zero] using angular_ne hc ho h₀ h₁ hn ha hb hne
    exact fun _ hp hq => rotation_ne hc ho (regular_of_mem hf) h₀ h₁ hn ha hb hne hp hq
  have he' := persists hi hg hz hw
  have hc' : Continuous (fun y : sourceFields s Q => (y.val,(0:Plane))) :=
    continuous_subtype_val.prodMk continuous_const
  filter_upwards [(hc'.tendsto x).eventually he'] with y hy
  exact hy y.2.2.2.1.1

theorem constant (i : Bool) : IsLocallyConstant (mark (s:=s) (Q:=Q) i) := by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro x
  have ht := (continuous_subtype_val.tendsto x).eventually
    (Zeros.saddles_persist (regular_of_mem x.2.1) (simple_of_mem x.2.1))
  by_cases he : (Zeros.saddles x).ncard = 2
  · filter_upwards [ht,local_test i x he] with y hy hg
    unfold mark; rw [hy,hg]
  filter_upwards [ht] with y hy
  simp [mark,hy,he]

theorem invariant (i : Bool) {x y : sourceFields s Q} (h : ConnectedComponents.mk x = ConnectedComponents.mk y) :
    mark i x ↔ mark i y :=
  Iff.of_eq ((constant i).apply_eq_of_isPreconnected isPreconnected_connectedComponent
    (ConnectedComponents.coe_eq_coe'.mp h) mem_connectedComponent)

theorem eigen_center (f : Coeff) (m a : Plane) :
    det (center f m) (a-m) = (tr f m)⁻¹^2 * det f a ∧
      tr (center f m) (a-m) = (tr f m)⁻¹ * tr f a := by
  have he := (change_spec Id2 (-m) f id_pos.ne').eigenvalues a
  simp only [act_id,←sub_eq_add_neg] at he
  rw [Affine.center,smul_tr,smul_det,he.1,he.2]
  exact ⟨rfl,rfl⟩

theorem jac_center (f : Coeff) (m a b : Plane) :
    act (jac (center f m) (a-m)) b = (tr f m)⁻¹ • act (jac f a) b := by
  have hu := (change_spec Id2 (-m) f id_pos.ne').derivative a
  have he := congrArg (fun x => act x b) hu
  simp only [act_comp,act_id,←sub_eq_add_neg] at he
  rw [←he,Affine.center]
  ext <;> simp [jac,act] <;> ring

theorem centered (i : Bool) (ht : 0 < tr f m) :
    detects (test i) (center f m) 0 ↔ detects (test i) f m := by
  have hr := inv_pos.mpr ht
  apply center_detect ht
  intro a b
  have hw : active (center f m,0,a-m,b-m) ↔ active (f,m,a,b) := by
    unfold active
    dsimp only
    rw [(eigen_center f m a).1,(eigen_center f m a).2,
      mul_pos_iff_of_pos_left (pow_pos hr 2),mul_pos_iff_of_pos_left hr]
  cases i
  · have he := jac_center f m m (a-m)
    rw [sub_self] at he
    unfold test
    rw [hw]
    simp only [Bool.false_eq_true,↓reduceIte,image,sub_zero,he,center_angle,scale_a,
      mul_pos_iff_of_pos_left hr,mul_pos_iff_of_pos_left (pow_pos hr 3)]
  apply and_congr hw
  apply exists_congr
  intro v
  have he : rot (center f m,0,a-m,b-m) v = (tr f m)⁻¹ * rot (f,m,a,b) v := by
    unfold rot
    dsimp only
    rw [jac_center]
    simp [wedge]; ring
  simp only [meets,center_angle,center_pole,he,mul_eq_zero,hr.ne',false_or,
    mul_pos_iff_of_pos_left (pow_pos hr 2),mul_pos_iff_of_pos_left hr]

end Chambers.Wall
