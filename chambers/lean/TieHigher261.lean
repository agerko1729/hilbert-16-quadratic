import TieOrder261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Tie
open Chambers.Affine Chambers.Signs
variable {x : Spot} {u v w : Plane} {a : Color} {f : Coeff} {m : Plane}

theorem branch (hi : ¬badInfinity x.1) (h : shade x v a) :
    ∃ q : Spot → Plane, q x = v ∧ ContinuousAt q x ∧
    ContinuousAt (fun y => ratio y.1 (q y)) x ∧ ∀ᶠ y in 𝓝 x, shade y (q y) a := by
  have hp := Sector.pole_ne hi h.1.1 h.1.2
  obtain ⟨r,hr,hs,he⟩ := root_branch' (left_ne_zero_of_mul hp) h.1.1 h.1.2
  let q : Spot → Plane := fun y => r y.1
  have hq : ContinuousAt q x := hs.comp continuous_fst.continuousAt
  have hv : q x = v := hr
  have hd : radial x.1 (q x,0) ≠ 0 := hv.symm ▸ right_ne_zero_of_mul hp
  have hu : ContinuousAt (fun y => ratio y.1 (q y)) x := by
    have ha : ContinuousAt (fun y => turn y.1 (q y)) x := by unfold turn; fun_prop
    have hb : ContinuousAt (fun y => radial y.1 (q y,0)) x := by unfold radial hom; fun_prop
    exact ha.div hb hd
  have hw : ContinuousAt (fun y => weight y.1 y.2 (q y)) x := by
    unfold weight turn aux mate wedge act adj jac hom; fun_prop
  have ht : Tendsto (fun y => (y,q y)) (𝓝 x) (𝓝 (x,v)) := by
    rw [←hv]; exact tendsto_id.prodMk_nhds hq
  refine ⟨q,hv,hq,hu,?_⟩
  filter_upwards [(continuous_fst.tendsto x).eventually he,
    hw.eventually_ne (y:=0) (by rw [hv]; exact h.2.1),
    ht.eventually (near_tint hp h.2.1)] with y h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃.trans h.2.2⟩

theorem higher.near {b : Bool} (h : higher x b) (hi : ¬badInfinity x.1) :
    ∀ᶠ y in 𝓝 x, higher y b := by
  obtain ⟨u,v,w,h,hd⟩ := h
  obtain ⟨p,hp,cp,_,ep⟩ := branch hi h.first
  obtain ⟨q,hq,cq,aq,eq⟩ := branch hi h.next
  obtain ⟨r,hr,cr,ar,er⟩ := branch hi h.last
  have ht : ContinuousAt (fun y => spins (p y) (q y) (r y)) x := by
    unfold spins wedge; fun_prop
  have hb : ∀ᶠ y in 𝓝 x, if b then ratio y.1 (r y)<ratio y.1 (q y) else ratio y.1 (q y)<ratio y.1 (r y) := by
    rw [←hq,←hr] at hd
    cases b
    · exact aq.eventually_lt ar hd
    exact ar.eventually_lt aq hd
  have ha : spins (p x) (q x) (r x) < 0 := by rw [hp,hq,hr]; exact h.direct
  filter_upwards [ep,eq,er,hb,ht.eventually_lt_const ha] with y h₁ h₂ h₃ h₄ h₅
  exact ⟨_,_,_,⟨h₁,h₂,h₃,h₅⟩,h₄⟩

theorem center_ratio (ht : 0 < tr f m) (v : Plane) : ratio (center f m) v = ratio f v := by
  have h := change_spec Id2 (-m) f id_pos.ne'
  have he := h.angular_derivative v (perp v)
  have hr := h.boundary v
  have hd : determinant Id2 = 1 := by norm_num [determinant,Id2,wedge]
  simp only [act_id,dang_turn,hd,one_mul] at he
  simp only [act_id] at hr
  unfold ratio Affine.center
  rw [smul_turn,smul_radial,he,mul_div_mul_left _ _ (inv_ne_zero ht.ne')]
  unfold radial
  dsimp only
  rw [hr]

theorem shade_center (ht : 0 < tr f m) (h : shade (f,m) v a) :
    shade (center f m,0) v a :=
  ⟨(center_root ht).mpr h.1,by
    simp only [center_weight]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero ht.ne')) h.2.1,
    (center_tint ht).trans h.2.2⟩

theorem higher.centered {b : Bool} (h : higher (f,m) b) (ht : 0 < tr f m) :
    higher (center f m,0) b := by
  obtain ⟨u,v,w,h,hh⟩ := h
  refine ⟨_,_,_,⟨shade_center ht h.first,shade_center ht h.next,shade_center ht h.last,h.direct⟩,?_⟩
  simpa only [center_ratio ht] using hh

end Chambers.Tie
