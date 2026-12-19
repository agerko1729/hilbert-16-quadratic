import SkiesMiddleCapture261
import DuplexFrames261

/-! If the nodal chart has zero offset, the secondary chart
has an invariant line in the direction of the larger tilted
root, and a factorization of its horizontal velocity. -/
open Set Function
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Chart Wheel
variable {f g : Coeff} {p : Plane} {M : Matrix2} {u : Plane}

theorem three_count (hi : ¬badInfinity f) (hs : SimpleZeros f) (hg : leadingTag f=2)
    (hh : (Zeros.saddles f).Nonempty) : (marks f).ncard=3 := by
  have hl := leading_of_good_infinity hi
  have hc := Zeros.index_sum hl hs
  have ht := Zeros.finite hl hs
  have ha : (marks f).Finite := ht.subset fun _ h=>h.1
  have hb : (Zeros.saddles f).Finite := ht.subset fun _ h=>h.1
  have hn := (ncard_pos hb).mpr hh
  have he : zeros f=marks f∪Zeros.saddles f := by
    ext p
    constructor
    · intro h
      rcases lt_or_gt_of_ne (hs p h) with hp|hp
      · exact .inr ⟨h,hp⟩
      exact .inl ⟨h,hp⟩
    rintro (h|h) <;> exact h.1
  have hd : Disjoint (marks f) (Zeros.saddles f) := disjoint_left.mpr fun _ h g=>h.2.not_gt g.2
  rw [he,ncard_union_eq hd ha hb,hg] at hc
  omega

structure Ruled (f : Coeff) (z a : ℝ) : Prop where
  large : 1<2*(1-f 3)*z
  root : (1-f 3)*z^2=z+f 5
  velocity : ∀x y : ℝ,(vel f (x,y)).1-z*(vel f (x,y)).2=
    (x-z*y-a)*(f 3*x+(1-(1-f 3)*z)*y+f 1+f 3*a)

theorem ruled (h : Rect f) (hpos : 0<f 6) (hsmall : f 3<1/2) (hfour : f 4=1)
    (ha : Pushes M u g f) (hr : Rect g) (hk' : 1<g 3) (hh : g 6=0) :
    ∃z a, Ruled f z a := by
  obtain ⟨a,b,c,d,e⟩ := h
  obtain ⟨r,s,t,l,n⟩ := hr
  have he (x : ℝ) : (M.1.1*x+u.1)*(M.1.2*x+u.2)+f 6=M.1.2*(vel g (x,0)).1 := by
    have h₀ := congrArg Prod.snd (ha.forward (x,0))
    simp [vel,hom,act,a,b,c,d,e,r,t,hh] at h₀ ⊢
    linarith only [h₀]
  have hn : M.1.2≠0 := by
    intro hn
    have h₁ := he 0
    have h₂ := he 1
    simp [hn] at h₁ h₂
    rcases mul_eq_zero.mp (show M.1.1*u.2=0 by linarith only [h₁,h₂]) with hk|hk
    · exact ha.nonsingular (by simp [determinant,wedge,hn,hk])
    rw [hk,mul_zero,zero_add] at h₁
    exact hpos.ne' h₁
  have h₀ := ha.boundary (1,0)
  have h₁ := congrArg Prod.fst h₀
  have h₂ := congrArg Prod.snd h₀
  simp [act,hom,c,d,e,t] at h₁ h₂
  have hk : M.1.1=g 3 := mul_right_cancel₀ hn (by linarith only [h₂])
  rw [←hk] at h₁
  have hyp : M.1.2=(1-2*f 3)*M.1.1+1 := by
    have hh₁ := (ha.eigenvalues (1,0)).1
    have hh₂ := (ha.eigenvalues (0,0)).1
    simp [tr,act,b,d,e,s,l,n,hfour,←hk] at hh₁ hh₂
    linarith only [hh₁,hh₂]
  have hx : 1<M.1.1 := hk.symm ▸ hk'
  have hy : 0<M.1.2 := by
    rw [hyp]
    exact add_pos (mul_pos (by linarith only [hsmall]) (zero_lt_one.trans hx)) zero_lt_one
  let z := M.1.1/M.1.2
  have hz : z*M.1.2=M.1.1 := div_mul_cancel₀ _ hn
  have hf : 1<2*(1-f 3)*z := by
    apply lt_of_mul_lt_mul_right _ hy.le
    rw [one_mul,mul_assoc,hz]
    linarith only [hyp,hx]
  have ht : (1-f 3)*z^2=z+f 5 := by
    unfold z
    rw [hfour] at h₁
    field_simp
    linarith only [h₁]
  let v := u.1-z*u.2
  have hline (y : ℝ) : (vel f (z*y+v,y)).1=z*(vel f (z*y+v,y)).2 := by
    let x := (y-u.2)/M.1.2
    have hg : act M (x,0)+u=(z*y+v,y) := by
      ext <;> simp [act,x,v,z] <;> field_simp <;> ring
    rw [←hg,ha.forward]
    have hs' : (vel g (x,0)).2=0 := by simp [vel,hom,hh,r,t]
    simp [act,hs',←hz,mul_assoc]
  refine ⟨z,v,hf,ht,fun x y=>?_⟩
  have hv := hline y
  simp [vel,hom,a,b,c,d,e,hfour] at hv ⊢
  linear_combination hv

theorem choice_if (hi : ¬badInfinity f) (hs : SimpleZeros f) (hg : angularTag f=3)
    (hl : leadingTag f=2) (hh : (Zeros.saddles f).Nonempty)
    (hr : ∀ {g M u},Pushes M u g f → Rect g → 1<g 3 → g 6≠0) : Ready f ∨ Ready (-f) := by
  obtain ⟨M,hM⟩ := Frames.select_frame hi hg (by omega)
  let v := change M 0 f
  have hu : Pushes M 0 f v := change_spec _ _ _ hM.direct.ne'
  have hw := form_processed hM.normal hM.odd
  have hj := shear_direct (right_ne_zero_of_mul (sides hM.normal hM.odd).1.ne')
  have hv : Pushes (shear v) (Chart.offset v) v (process v) := change_spec _ _ _ hj.ne'
  have hx : 0<determinant (compose (shear v) M) := by rw [det_comp];exact mul_pos hj hM.direct
  have hp := hu.comp hv
  obtain ⟨hl',_⟩ := Node.Elliptic.direct_tags hp hi hx
  have htag : leadingTag (process v)=2 := hl'.symm.trans hl
  have hk : 1<process v 3 := by rcases (show Form (process v) from hw).tags with hx|hx;omega;exact hx.1
  obtain ⟨s,hs',hd⟩ := hh
  have hn := three_count (mt hp.inverse.infinity hi) (simple_push hp hs) htag
    ⟨_,by change vel _ _=0;rw [hp.forward,show vel f s=0 from hs',act_zero],(hp.eigenvalues s).2.trans_lt hd⟩
  rcases ready_rect hw (hr hp.inverse hw.1 hk) hk hn with ha|ha
  · exact .inl (ha.push hp.inverse)
  exact .inr (ha.push (neg_push hp.inverse))
end Chambers.Skies.Median