import SecLiftNorm261
import SecRotor261

/-! Conjugate a clockwise angular turn into a direct
secant frame. The associated positive quadratic is
the wedge of the turned velocity with the old velocity. -/
open Set
noncomputable section
namespace Chambers.SecPair
open Node Node.Elliptic Chambers.Affine
variable {f g : Coeff} {a b c t : ℝ} {A N : Matrix2}

def fits (g : Coeff) (N : Matrix2) :=
  ∃ u v : ℝ, ∀ p, ang g p=wedge (act N p) p*(u*p.1+v*p.2)

def conjug (A N : Matrix2) := compose (compose A N) (inv A)

theorem conj_action (hA : determinant A≠0) (N : Matrix2) : compose (conjug A N) A=compose A N := by
  rw [conjug,associate,inv_comp A hA,comp_id]

theorem conj_wedge (hA : determinant A≠0) (p : Plane) :
    wedge (act (conjug A (M a b (-t))) (act A p)) (act A p)=determinant A*t*Q a b p := by
  rw [←act_comp,conj_action hA,act_comp,act_wedge,sign];ring

theorem conj_positive (hd : b^2<4*a) (ht : 0<t) (hA : 0<determinant A) (p : Plane) (hp : p≠0) :
    0<wedge (act (conjug A (M a b (-t))) p) p := by
  have hn : act (inv A) p≠0 := by
    intro h;apply hp;rw [←act_inv A p hA.ne',h,act_zero]
  rw [←act_inv A p hA.ne',conj_wedge hA.ne']
  exact mul_pos (mul_pos hA ht) (Q_pos hd hn)

theorem fits_push (ht : 0<t) (hf : Factored f a b) (hg : Pushes A 0 (c • f) g) :
    fits g (conjug A (M a b (-t))) := by
  obtain ⟨u,v,hf⟩ := hf
  let L := fun p : Plane => u*p.1+v*p.2
  refine ⟨c/t*L (inv A).1,c/t*L (inv A).2,fun p => ?_⟩
  have hv : c/t*L (inv A).1*p.1+c/t*L (inv A).2*p.2=c/t*L (act (inv A) p) := by unfold L act;ring
  rw [hv,←act_inv A p hg.nonsingular,conj_wedge hg.nonsingular,inv_act A _ hg.nonsingular]
  let q := act (inv A) p
  have he : ang g (act A q)=determinant A*c*ang f q := by
    change wedge (act A q) (hom g (act A q) 0)=_
    rw [hg.boundary,act_wedge,smul_hom]
    simp [wedge,ang];ring
  rw [he,hf]
  unfold L q
  field_simp

theorem build {v h d : ℝ} (hgap : SecWeak.Gap a v h) (hf : fits (SecWeak.S a v h d) N)
    (hn : trace N=2) (hp : ∀ p : Plane,p≠0 → 0<wedge (act N p) p) :
    ∃ (P : Base) (s : ℝ), P.Valid ∧ P.W=SecWeak.S a v h d ∧ 0<s ∧ s<1 ∧ P.B s=(1-s) • N := by
  let z := -N.1.2
  have hz : 0<z := by simpa [z,wedge,act] using hp (1,0) (by simp)
  let x := (N.2.2-N.1.1)/z
  let u := N.2.1/z
  have hx : z*x=N.2.2-N.1.1 := mul_div_cancel₀ _ hz.ne'
  have hu : z*u=N.2.1 := mul_div_cancel₀ _ hz.ne'
  have hv (p : Plane) : wedge (act N p) p=z*(p.1^2-x*p.1*p.2+u*p.2^2) := by
    unfold act wedge z at *
    linear_combination p.1*p.2*hx-p.2^2*hu
  have ha : x^2<4*u := by
    have h := hp (x/2,1) (by simp)
    rw [hv] at h
    have he := pos_of_mul_pos_right h hz.le
    nlinarith only [he]
  obtain ⟨q,l,hq⟩ := hf
  let r := z*l
  have he : z*q= -1 := by
    have h := hq (1,0)
    rw [hv] at h
    simpa [ang,hom,SecWeak.S] using h.symm
  have hm (p : Plane) :
      ang (SecWeak.S a v h d) p=(p.1^2-x*p.1*p.2+u*p.2^2)*(-p.1+r*p.2) := by
    rw [hq,hv]
    unfold r;linear_combination (p.1^2-x*p.1*p.2+u*p.2^2)*p.1*he
  have h₁ := hm (0,1)
  have h₂ := hm (1,1)
  have h₃ := hm (-1,1)
  simp [ang,hom,SecWeak.S] at h₁ h₂ h₃
  let P : Base := ((x,u),(r,v))
  have he₁ : P.a=a := by change v+1-u-x*r=a;linarith only [h₂,h₃]
  have he₂ : -P.d=d := by change -(x+r)=d;linarith only [h₁,h₂,h₃]
  have he₃ : -P.h=h := by change -(x+r-r*u)=h;linarith only [h₁,h₂,h₃]
  let s := z/(1+z)
  have hs : 0<1+z := by linarith only [hz]
  refine ⟨P,s,⟨ha,?_⟩,?_,div_pos hz hs,(div_lt_one hs).mpr (by linarith),?_⟩
  · rw [he₁,show P.h= -h by linarith only [he₃]]
    exact ⟨hgap.1,by rw [neg_sq];exact hgap.2⟩
  · rw [Base.W,he₁,he₂,he₃];rfl
  unfold trace at hn
  have h₄ : z= -N.1.2 := rfl
  ext <;> simp [Base.B,Base.x,Base.u,P,s] <;> field_simp <;> linarith only [hx,hu,hn,h₄]

end Chambers.SecPair
