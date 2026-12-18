import BautinChart261

/-! A direction of the cubic giving a global comparison.
The existence argument uses the outer root on the side
opposite the sign of the second harmonic coordinate. -/
open Function Filter Set
noncomputable section
namespace Chambers.Bautin
open Chambers.Affine
variable {a : Plane}

def G (a : Plane) (r : ℝ) := a.2*r^3+(5-3*a.1)*r^2-3*a.2*r+a.1-1
def dG (a : Plane) (r : ℝ) := 3*a.2*r^2+2*(5-3*a.1)*r-3*a.2

private theorem left_root (a b : ℝ) (hb : 0<b) :
    ∃ r : ℝ, G (a,b) r=0 ∧ r*dG (a,b) r<0 := by
  let g := fun t => G (a,b) (-t)
  have hc : Continuous g := by unfold g G; fun_prop
  let L := 2 + (|5-3*a|+3*b+|a-1|)/b
  have hL : 1 < L := by
    have h : 0 ≤ (|5-3*a|+3*b+|a-1|)/b := by positivity
    dsimp [L]; linarith
  have hbig : g L < 0 := by
    have he : L*b=2*b+|5-3*a|+3*b+|a-1| := by dsimp [L];field_simp;ring
    have hm := mul_le_mul_of_nonneg_right (le_abs_self (5-3*a)) (sq_nonneg L)
    have hp := mul_lt_mul_of_pos_left (show L<L^2 by nlinarith) hb
    have hn := mul_le_mul_of_nonneg_left (show 1≤L^2 by nlinarith) (abs_nonneg (a-1))
    have hh := mul_pos hb (show 0<L^2 by positivity)
    dsimp only [g,G]
    linarith only [congrArg (· * L^2) he,hm,hp,hn,hh,le_abs_self (a-1)]
  rcases lt_or_ge 1 a with ha | ha
  · have hu : 0 < g 0 := by simp [g,G,ha]
    obtain ⟨x,hx,he⟩ := intermediate_value_Ioo' (show 0≤L by linarith) hc.continuousOn ⟨hbig,hu⟩
    refine ⟨-x,he,?_⟩
    have h₁ := mul_pos hb hx.1
    have h₂ := mul_pos hb (pow_pos hx.1 3)
    dsimp [g,G,dG] at he ⊢
    linarith only [he,h₁,h₂,ha]
  have hu : 0 < g 1 := by dsimp [g,G]; linarith
  obtain ⟨x,hx,he⟩ := intermediate_value_Ioo' hL.le hc.continuousOn ⟨hbig,hu⟩
  refine ⟨-x,he,?_⟩
  have h₁ := mul_pos hb (show 0<x by linarith [hx.1])
  have h₂ := mul_lt_mul_of_pos_left (show 1<x^2 by nlinarith [hx.1]) (show 0<5-3*a by linarith)
  dsimp [g,G,dG] at he ⊢
  linarith only [he,h₁,h₂]

theorem choose_root (h : a.2 ≠ 0) : ∃ r : ℝ, G a r=0 ∧ r*dG a r<0 := by
  rcases lt_or_gt_of_ne h with h|h
  · obtain ⟨r,hg,hd⟩ := left_root a.1 (-a.2) (neg_pos.mpr h)
    refine ⟨-r,?_,?_⟩
    · unfold G at hg ⊢; linarith
    unfold dG at hd ⊢; linarith
  exact left_root a.1 a.2 h

def V (a : Plane) (r : ℝ) := a.2*(r^2-1)+(5-2*a.1)*r
def matrix (r s : ℝ) : Matrix2 := ((s*r,s),(-s,s*r))
def horizontal (u n : ℝ) : Coeff :=
  ![0,0,1,u,3*n,(1-2*u)/5,0,-1,0,0,1+u,n]

theorem oriented {r s u : ℝ} (hs : s≠0) (hg : G a r=0)
    (hu : u=s*V a r) (he : 1+3*u=5*r*s) : Pushes (matrix r s) 0 (horizontal u (-s)) (F a) := by
  have hd : determinant (matrix r s)=s^2*(r^2+1) := by unfold determinant matrix wedge;ring
  refine ⟨by rw [hd];positivity,?_⟩
  rintro ⟨⟨x,y⟩,w⟩
  rw [ext_apply]
  ext <;> simp [pairH,act,matrix,F,horizontal,hom]
  · dsimp only [V,G] at hu hg
    linear_combination s^2*(y^2-x^2)*hg - s*(r*x^2+2*x*y-r*y^2)*hu + s*(x*y-r*y^2/5)*he
  dsimp only [V,G] at hu hg
  linear_combination 2*s^2*x*y*hg - s*(x^2-2*r*x*y-y^2)*hu - s*(r*x*y+y^2/5)*he

structure Horizontal (u n : ℝ) : Prop where
  lower : 0<1+3*u
  index : u≠0
  corner : 1-2*u≠0
  damping : n≠0
  strength : (1+3*u)^2-5*n^2*(3+4*u) ≠ 0

theorem choice (ha : a ∈ BautinBands.canonical) :
    ∃ u n M, Horizontal u n ∧ Pushes M 0 (horizontal u n) (F a) := by
  have hb := left_ne_zero_of_mul ha.1.ne'
  have hT := right_ne_zero_of_mul ha.1.ne'
  obtain ⟨r,hg,hr⟩ := choose_root hb
  let s := -1/dG a r
  have hs : s≠0 := div_ne_zero (by norm_num) (right_ne_zero_of_mul hr.ne)
  have he : s*dG a r= -1 := div_mul_cancel₀ _ (right_ne_zero_of_mul hr.ne)
  let u := s*V a r
  have hu : 1+3*u=5*r*s := by
    dsimp only [u,V,dG] at he ⊢
    linear_combination he
  have hm : Pushes (matrix r s) 0 (horizontal u (-s)) (F a) := oriented hs hg rfl hu
  refine ⟨u,-s,matrix r s,⟨?_,?_,?_,neg_ne_zero.mpr hs,?_⟩,hm⟩
  · have hp : 0 < r*s := by
      have hh := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hs) hr
      rw [show s^2*(r*dG a r)=r*s*(s*dG a r) by ring,he] at hh
      linarith
    rw [hu]; linarith
  · intro hz
    have hi := ((good_iff a ha.1).mpr ha).1
    have hbad : ¬badInfinity (horizontal u (-s)) := fun he => hi (hm.infinity he)
    apply leading_of_good_infinity hbad (1,0) (by simp)
    simp [hom,horizontal,hz]
  · intro hz
    have hv : V a r = r := by
      apply mul_left_cancel₀ hs
      linarith only [hu,hz,show u=s*V a r from rfl]
    have hbad : 2*r*BautinBands.T a.1 a.2=0 := by
      dsimp [BautinBands.T,G,V] at hv hg ⊢
      linear_combination -a.2*hg + (a.2*r-(a.1-1))*hv
    exact mul_ne_zero (mul_ne_zero (by norm_num) (left_ne_zero_of_mul hr.ne)) hT hbad
  have hv : s*a.2*(r^2+1)^2= -r^2+(3+4*u)/5 := by
    have h := congrArg Prod.snd (hm.action ((r,-1),0))
    rw [ext_apply] at h
    simp [pairH,act,matrix,F,horizontal,hom] at h
    apply mul_left_cancel₀ hs
    linear_combination h - 2*s*hu/5
  have ht : (1+3*u)^2-5*(-s)^2*(3+4*u) = -25*s^3*a.2*(r^2+1)^2 := by
    rw [hu];linear_combination 25*s^2*hv
  rw [ht];exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hs)) hb) (by positivity)

end Chambers.Bautin
