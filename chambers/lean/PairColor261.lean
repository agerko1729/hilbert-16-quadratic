import Paint261
import PairsBirth261
open Set
noncomputable section
namespace Chambers.Pairs
open Chambers.Affine Chambers.Signs
variable {p : Params} {r : ℝ} {a b e : Color}

def sign (z : ℝ) (k : Bool) := if k then 0 < z else z < 0
def signs (x y : ℝ) (a : Color) := sign (-x) a.1 ∧ sign y a.2

theorem sign_data {k : Bool} {z : ℝ} (h : sign z k) : z ≠ 0 ∧ decide (0 < z) = k := by
  cases k
  · change z < 0 at h
    exact ⟨h.ne,by simp [h.not_gt]⟩
  change 0 < z at h
  exact ⟨h.ne',by simp [h]⟩

theorem sign_mul {k : Bool} {x y : ℝ} (h : 0 < x) (hy : sign y k) : sign (x*y) k := by
  cases k
  · exact mul_neg_of_pos_of_neg h hy
  exact mul_pos h hy

theorem marked {z : Spot} {v : Plane} (h : Signs.root z.1 v)
    (ht : signs (Sector.pole z.1 v) (weight z.1 z.2 v) a) : shade z v a := by
  obtain ⟨_,hp⟩ := sign_data ht.1
  obtain ⟨hw,hq⟩ := sign_data ht.2
  exact ⟨h,hw,Prod.ext (by simpa [tint] using hp) hq⟩

theorem across (ht : signs (u p) (d p) a) : shade (F p,0) (1,0) a := by
  apply marked
  · simp [Signs.root,ang,hom,F]
  simpa [Sector.pole,turn,radial,hom,F,weight,aux,mate,adj,jac,wedge,act] using ht

def P (p : Params) (r : ℝ) := (n p-r)*((1+u p)*r+d p)
def A (p : Params) (r : ℝ) := d p*(2*n p*c p+(4*(n p)^2+c p)*r)-
  (1+u p+c p)*(2*n p*r+c p)+(d p+2*n p)*r-u p
def J (p : Params) (r : ℝ) := (n p-r)*A p r

set_option maxHeartbeats 500000 in
theorem slant (hr : H p r = 0) (hs : signs (P p r) (J p r) a) :
    shade (F p,0) (r,1) a := by
  unfold H at hr
  have hz : ang (F p) (r,1) = 0 := by simp [ang,hom,F]; linear_combination hr
  have ht : turn (F p) (r,1) = 2*(1+r^2)*(n p-r) := by
    simp [turn,F]
    linear_combination 3*r*hr
  have hd : radial (F p) ((r,1),0) = (1+r^2)*((1+u p)*r+d p) := by
    simp [radial,hom,F]
    linear_combination -r*hr
  have ha : aux (F p) 0 (r,1) = A p r := by
    simp [aux,mate,act,adj,jac,F,hom,wedge,A]
    linear_combination (d p*(r+2*n p)-(1+u p+c p))*hr
  have hp : -Sector.pole (F p) (r,1) = 2*(1+r^2)^2*(-P p r) := by
    rw [Sector.pole,ht,hd,P]; ring
  have hj : weight (F p) 0 (r,1) = 2*(1+r^2)*J p r := by
    rw [weight,ht,ha,J]; ring
  apply marked (z:=(F p,0)) (v:=(r,1)) ⟨by simp,hz⟩
  simp only [signs,hp,hj]
  exact ⟨sign_mul (by positivity) hs.1,sign_mul (by positivity) hs.2⟩

def L (p : Params) := (n p)^2+c p
def sgns (p : Params) (b e : Color) : Prop :=
  ∀ z : ℝ, 0 < z → z^2=L p →
    signs (P p (n p+z)) (J p (n p+z)) b ∧ signs (P p (n p-z)) (J p (n p-z)) e

theorem full3 (hi : ¬badInfinity (F p)) (hk : angularTag (F p) = 3)
    (ha : signs (u p) (d p) a) (hL : 0 < L p) (hs : sgns p b e) :
    full (F p,0) (Signs.triple a b e) := by
  let z := Real.sqrt (L p)
  have hz : 0 < z := Real.sqrt_pos.mpr hL
  have hz' : z^2 = L p := Real.sq_sqrt hL.le
  obtain ⟨h₁,h₂⟩ := hs z hz hz'
  unfold L at hz'
  have h₃ : H p (n p+z) = 0 := by unfold H; linear_combination hz'
  have h₄ : H p (n p-z) = 0 := by unfold H; linear_combination hz'
  exact trio hi hk (across ha) (slant h₃ h₁) (slant h₄ h₂) (by simp [spins,wedge]; linarith)

end Chambers.Pairs
