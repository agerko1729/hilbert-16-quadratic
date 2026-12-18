import PairRows261
import TieHigher261
open Set
noncomputable section
namespace Chambers.Pairs
open Chambers.Affine Chambers.Signs
variable {p : Params} {r : ℝ} {b : Bool}

theorem angular_ratio (hr : H p r=0) :
    Tie.ratio (F p) (r,1) = 2*(n p-r)/((1+u p)*r+d p) := by
  unfold H at hr
  have ht : turn (F p) (r,1) = 2*(1+r^2)*(n p-r) := by
    simp [turn,F]
    linear_combination 3*r*hr
  have hd : radial (F p) ((r,1),0) = (1+r^2)*((1+u p)*r+d p) := by
    simp [radial,hom,F]
    linear_combination -r*hr
  rw [Tie.ratio,ht,hd,show 2*(1+r^2)*(n p-r)=(1+r^2)*(2*(n p-r)) by ring,
    mul_div_mul_left _ _ (by positivity : 1+r^2 ≠ 0)]

theorem higher (ha : signs (u p) (d p) nm) (hL : 0 < L p) (hs : sgns p np np)
    (he : sign ((1+u p)*n p+d p) b) : Tie.higher (F p,0) b := by
  let z := Real.sqrt (L p)
  have hz : 0 < z := Real.sqrt_pos.mpr hL
  have hz' : z^2 = L p := Real.sq_sqrt hL.le
  obtain ⟨h₁,h₂⟩ := hs z hz hz'
  unfold L at hz'
  have h₃ : H p (n p+z) = 0 := by unfold H; linear_combination hz'
  have h₄ : H p (n p-z) = 0 := by unfold H; linear_combination hz'
  have ht : Tie.Frame (F p,0) (1,0) (n p+z,1) (n p-z,1) :=
    ⟨across ha,slant h₃ h₁,slant h₄ h₂,by simp [spins,wedge]; linarith⟩
  let a := (1+u p)*(n p+z)+d p
  let e := -((1+u p)*(n p-z)+d p)
  have hp : 0 < a := by
    have hh : 0 < -P p (n p+z) := h₁.1
    have hv : 0 < z*a := by unfold P at hh; unfold a; linarith only [hh]
    exact pos_of_mul_pos_right hv hz.le
  have hq : 0 < e := by
    have hh : 0 < -P p (n p-z) := h₂.1
    have hv : 0 < z*e := by unfold P at hh; unfold e; linarith only [hh]
    exact pos_of_mul_pos_right hv hz.le
  have hm : Tie.ratio (F p) (n p+z,1) = -(2*z/a) := by rw [angular_ratio h₃]; unfold a; ring
  have hn : Tie.ratio (F p) (n p-z,1) = -(2*z/e) := by rw [angular_ratio h₄]; unfold e; rw [div_neg]; ring
  refine ⟨_,_,_,ht,?_⟩
  have hr : a-e=2*((1+u p)*n p+d p) := by unfold a e; ring
  have hu : 0 < 2*z := by positivity
  cases b
  · change (1+u p)*n p+d p<0 at he
    change Tie.ratio (F p) (n p+z,1) < Tie.ratio (F p) (n p-z,1)
    rw [hm,hn,neg_lt_neg_iff]
    exact div_lt_div_of_pos_left hu hp (by linarith)
  change 0<(1+u p)*n p+d p at he
  change Tie.ratio (F p) (n p-z,1) < Tie.ratio (F p) (n p+z,1)
  rw [hm,hn,neg_lt_neg_iff]
  exact div_lt_div_of_pos_left hu hq (by linarith)

theorem peak1 : Tie.higher (F (0,1,-1/2),0) true := by
  apply higher
  · norm_num [signs,sign,h,n,d,u,c,np,nm]
  · norm_num [L,n,c,h]
  · intro z hz he
    norm_num [L,n,c,h] at he
    have h₁ : 115469/100000 < z := by nlinarith
    have h₂ : z < 115472/100000 := by nlinarith
    norm_num [signs,sign,P,J,A,h,n,d,u,c,np,nm,sm,sp]
    repeat' constructor
    all_goals nlinarith only [he,h₁,h₂]
  norm_num [sign,h,n,d,u,c]

theorem peak19 : Tie.higher (F (-20/121,-512/213,-1/104),0) false := by
  apply higher
  · norm_num [signs,sign,h,n,d,u,c,np,nm]
  · norm_num [L,n,c,h]
  · intro z hz he
    norm_num [L,n,c,h] at he
    have h₁ : 241794/100000 < z := by nlinarith
    have h₂ : z < 241797/100000 := by nlinarith
    norm_num [signs,sign,P,J,A,h,n,d,u,c,np,nm,sm,sp]
    repeat' constructor
    all_goals nlinarith only [he,h₁,h₂]
  norm_num [sign,h,n,d,u,c]

end Chambers.Pairs
