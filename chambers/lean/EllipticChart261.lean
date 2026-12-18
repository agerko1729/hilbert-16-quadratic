import EllipticFrame261

/-! Transfer of the nonzero polynomial test to Perko's
rectangular chart by two affine changes with positive determinant. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Node.Elliptic
open Chambers.Affine Chart
variable {a b : ℝ} {f g : Coeff}

def key (g : Coeff) := g 10*(g 10+g 3)*(g 10+2*g 3)*(g 4*g 10+g 11*(g 10-2*g 3))

theorem extracts (h : Pushes (align (edge a f)) 0 f g) :
    code a f = Affine.sq (edge a f)^10*key g := by
  let v := edge a f
  let z := Affine.sq v
  have he (u : Plane) : rawV a f u=hom g (act (align v) u) 0 := (h.boundary u).symm
  have h₁ : firstV a f=(g 3*z^2,g 9*z^2) := by
    rw [firstV,he,align_edge];simp [hom,z]
  have h₂ : lastV a f=(g 5*z^2,g 11*z^2) := by
    rw [lastV,he,align_cross];simp [hom,z]
  have h₃ : midV a f=(g 4*z^2,g 10*z^2) := by
    rw [midV,he,act_add,align_edge,align_cross,h₁,h₂]
    ext <;> simp [hom,z] <;> ring
  unfold code key
  rw [h₁,h₂,h₃];dsimp only
  change _=z^10*_
  ring

theorem horizontal (hd : b^2<4*a) (hf : Factored f a b) (hc : code a f≠0) :
    ∃ A g, 0<determinant A ∧ Pushes A 0 f g ∧ g 9=0 ∧ key g≠0 := by
  let v := edge a f
  have hn : v≠0 := by
    intro he
    apply hc
    change edge a f=0 at he
    simp [code,midV,lastV,firstV,rawV,he,align,act]
  have hm : 0<determinant (align v) := (align_det _).symm ▸ sq_pos hn
  let g := change (align v) 0 f
  have h : Pushes (align v) 0 f g := change_spec _ _ _ hm.ne'
  have he := h.angular v
  rw [align_edge,edge_root hf hd,mul_zero] at he
  simp [ang,hom,(sq_pos hn).ne'] at he
  exact ⟨_,g,hm,h,he,right_ne_zero_of_mul ((extracts h).symm.trans_ne hc)⟩

theorem shear_key (h : f 9=0) (hc : key f≠0) :
    ∃ A u g, 0<determinant A ∧ Pushes A u f g ∧ Rect g ∧ g 3≠ -(1/2) ∧ g 3≠ -1 ∧ g 4≠0 := by
  have he := left_ne_zero_of_mul (left_ne_zero_of_mul hc)
  have h₁ := left_ne_zero_of_mul he
  have h₀ := right_ne_zero_of_mul he
  have h₂ := right_ne_zero_of_mul (left_ne_zero_of_mul hc)
  have h₃ := right_ne_zero_of_mul hc
  let g := process f
  have hd := shear_direct h₁
  have hp : Pushes (shear f) (offset f) f g := change_spec _ _ _ hd.ne'
  have hq : g 3*f 10=f 3 := by
    apply mul_left_cancel₀ h₁
    have he := congrArg Prod.fst (hp.boundary (1,0))
    simp [shear,act,hom,h] at he
    linear_combination he
  have hb : g 4*(f 10)^2=f 4*f 10+f 11*(f 10-2*f 3) := by
    have he := congrArg Prod.fst (hp.boundary (1,1))
    have hk := congrArg Prod.fst (hp.boundary (-1,1))
    simp [shear,act,hom,h] at he hk
    linear_combination (he-hk)/2-2*f 11*hq
  refine ⟨_,_,g,hd,hp,processed h₁ h,?_,?_,?_⟩
  · intro he
    rw [he] at hq
    apply h₂
    linarith only [hq]
  · intro he
    rw [he] at hq
    apply h₀
    linarith only [hq]
  exact left_ne_zero_of_mul (hb.trans_ne h₃)

theorem chart (hd : b^2<4*a) (hf : Factored f a b) (hc : code a f≠0)
    (hb : ¬badInfinity f) (hl : leadingTag f=0) (ha : angularTag f=1) :
    ∃ A u g, 0<determinant A ∧ Pushes A u f g ∧ Rect g ∧
      (g 3<0 ∨ 1<g 3) ∧ (g 4)^2+4*(1-g 3)*g 5<0 ∧ g 3≠ -(1/2) ∧ g 3≠ -1 ∧ g 4≠0 := by
  obtain ⟨A,G,hA,hG,h₁,h₂⟩ := horizontal hd hf hc
  obtain ⟨B,u,g,hB,hg,hrect,hq,hn,hk⟩ := shear_key h₁ h₂
  have h := hG.comp hg
  have hm : 0<determinant (compose B A) := by rw [det_comp];exact mul_pos hB hA
  obtain ⟨hl',ha'⟩ := direct_tags h hb hm
  obtain ⟨hr,hs⟩ := degree_zero hrect (fun hi => hb (h.inverse.infinity hi))
    (hl'.symm.trans hl) (ha'.symm.trans ha)
  exact ⟨_,_,_,hm,h,hrect,hr,hs,hq,hn,hk⟩

end Chambers.Node.Elliptic
