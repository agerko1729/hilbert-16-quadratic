import SectorBranch261
import TwoSides261

/-! Sector distinctions survive the affine centering used in
the exact component reduction. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sector
open Chambers.Affine
variable {f : Coeff} {m : Plane} {σ d : ℝ} {Q : ℕ∞ × ℕ∞ → Prop}

theorem center_zero (ht : 0 < tr f m) (a : Plane) :
    a-m ∈ zeros (center f m) ↔ a ∈ zeros f := by
  have he := (change_spec Id2 (-m) f id_pos.ne').forward a
  simp only [act_id,←sub_eq_add_neg] at he
  change hom (_ • _) _ _ = 0 ↔ vel f a = 0
  rw [smul_hom,smul_eq_zero,or_iff_right (inv_ne_zero ht.ne')]
  change vel (change Id2 (-m) f) _ = 0 ↔ _
  rw [he]

theorem center_detect {P : Pairing → Prop} (ht : 0 < tr f m)
    (he : ∀ a b, P (center f m,0,a-m,b-m) ↔ P (f,m,a,b)) :
    detects P (center f m) 0 ↔ detects P f m := by
  constructor
  · rintro ⟨u,hu,v,hv,hn,hn',hg⟩
    refine ⟨u+m,(center_zero ht _).mp ?_,v+m,(center_zero ht _).mp ?_,
      ?_,?_,(he _ _).mp ?_⟩
    · simpa using hu
    · simpa using hv
    · simpa using hn
    · simpa using hn'
    · simpa using hg
  rintro ⟨a,ha,b,hb,hn,hn',hg⟩
  exact ⟨a-m,(center_zero ht _).mpr ha,b-m,(center_zero ht _).mpr hb,
    sub_ne_zero.mpr hn,sub_ne_zero.mpr hn',(he _ _).mpr hg⟩

theorem center_angle (f : Coeff) (m v : Plane) :
    ang (center f m) v = (tr f m)⁻¹ * ang f v := by
  have he := (change_spec Id2 (-m) f id_pos.ne').angular v
  have hd : determinant Id2 = 1 := by norm_num [determinant,Id2,wedge]
  rw [act_id,hd,one_mul] at he
  rw [Affine.center,smul_ang,he]

theorem center_pole (f : Coeff) (m v : Plane) :
    pole (center f m) v = (tr f m)⁻¹^2 * pole f v := by
  have h := change_spec Id2 (-m) f id_pos.ne'
  have he := h.angular_derivative v (perp v)
  have hr := h.boundary v
  have hd : determinant Id2 = 1 := by norm_num [determinant,Id2,wedge]
  simp only [act_id,dang_turn,hd,one_mul] at he
  simp only [act_id] at hr
  unfold pole Affine.center
  rw [smul_turn,smul_radial,he]
  unfold radial
  dsimp only
  rw [hr]
  ring

theorem centered (ht : 0 < tr f m) : detects split (center f m) 0 ↔ detects split f m := by
  apply center_detect ht
  intro a b
  apply exists_congr
  intro v
  simp only [sees,center_angle,center_pole,area,sub_zero,mul_eq_zero,
    inv_ne_zero ht.ne',false_or]
  rw [mul_neg_iff]
  simp [sq_pos_of_ne_zero ht.ne',(sq_pos_of_ne_zero ht.ne').not_gt]

theorem marked {P : Coeff → Plane → Prop} (h : Hopf.Clean f m)
    (hu : Hopf.Local f m d) (hd : d < 0) (ha : 0 < (jac f m).2.1)
    (hp : ∀ᶠ u : Coeff × Plane in 𝓝 (f,m), vel u.1 u.2 = 0 → 0 < tr u.1 u.2 → P u.1 u.2)
    (hs : ∀ g p, 0 < tr g p → P g p → P (center g p) 0)
    {q : Profile} (hq : Hopf.lifted f = q) (hσ : Double.sign q = σ) :
    ∃ y : sourceFields σ equalCounts, Hopf.row y = (q,1,1) ∧ P y 0 := by
  obtain ⟨t,⟨hh,hr,hc,hi⟩,hf,he⟩ := ((h.source_side hu hd ha).and
    ((Hopf.detune_limit f m).eventually (h.profile.and hp))).exists
  let g := Hopf.detune f m t
  have hv : vel g m = 0 := (Hopf.detune_zero _ _ _).trans h.zero
  have h' : profile g = q := (hf hv hr).trans hq
  have he' : sigma g = σ := (congrArg Double.sign h').trans hσ
  have hj := center_joined hh hr
  have hn : sizes (center g m) 0 = (1,1) := (sizes_center hr).symm.trans hi
  have hx : center g m ∈ sourceFields σ equalCounts := by
    refine ⟨hj.target_mem,(sigma_joined hj).symm.trans he',center_spec hv hr,hc.center hr,?_,?_⟩
    · exact occupied_iff.2 (by rw [hn]; norm_num)
    · rw [hn]; rfl
  exact ⟨⟨_,hx⟩,Prod.ext ((profile_eq (mk_eq_of_joined hj.joined_subtype)).symm.trans h') hn,
    hs g m hr (he hv hr)⟩

theorem marked_split (h : Hopf.Clean f m)
    (hu : Hopf.Local f m d) (hd : d < 0) (ha : 0 < (jac f m).2.1)
    {q : Profile} (hq : Hopf.lifted f = q) (hσ : Double.sign q = σ) :
    ∃ y : sourceFields σ equalCounts, Hopf.row y = (q,1,1) ∧
      (detects split y 0 ↔ detects split f m) := by
  have hc := CW.of_focus (by rw [h.trace]; linarith [h.positive]) ha
  apply marked (P:=fun g p => detects split g p ↔ detects split f m) h hu hd ha _ _ hq hσ
  · exact (near h.infinite h.simple h.zero hc).mono fun w he hw _ => he hw
  · exact fun _ _ ht he => (centered ht).trans he

end Chambers.Sector
