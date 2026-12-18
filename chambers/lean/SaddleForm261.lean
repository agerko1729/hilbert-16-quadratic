import SaddleFrames261
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Saddle pair normal form

The two distinct saddles normalize to (1,0) and (-1,0). Take the x²
and xy coefficient columns of the transformed map as a basis of target
space. A left action is used here to represent a field, never to
transfer a trajectory.
-/
open Set Function
noncomputable section
namespace Chambers.SaddleForm
open Chambers.Affine

def standard (c d h k : ℝ) : Coeff := ![-1,0,d,1,0,c, 0,0,k,0,1,h]

def Good (c d h k : ℝ) : Prop :=
  c+h^2 < 0 ∧ k^2 < 1 ∧ (d+2*h*k)^2 < 4*(-c-h^2)*(1-k^2)

theorem standard_vel (c d h k x y : ℝ) :
    vel (standard c d h k) (x,y) = (x^2-1+c*y^2+d*y,y*(x+h*y+k)) := by
  ext <;> simp [standard,vel,hom] <;> ring

theorem standard_det (c d h k x y : ℝ) :
    det (standard c d h k) (x,y) = 2*x*(x+2*h*y+k) - (2*c*y+d)*y := by
  simp [standard,det]; ring

theorem standard_leading (c d h k x y : ℝ) :
    determinant (matrix (standard c d h k) (x,y) 0) =
      2*((x+h*y)^2 - (c+h^2)*y^2) := by
  simp [standard,matrix,determinant,wedge]; ring

private lemma quadratic {a b c : ℝ} (ha : a < 0) :
    (∀ y : ℝ, a*y^2 + b*y + c ≠ 0) ↔ b^2 < 4*a*c := by
  constructor
  · intro H
    by_contra! h
    let D := Real.sqrt (b^2-4*a*c)
    have hD : D^2 = b^2-4*a*c := Real.sq_sqrt (sub_nonneg.mpr h)
    apply H ((D-b)/(2*a))
    field_simp [ha.ne]
    nlinarith only [hD]
  · intro H y hh
    have h₁ : (2*a*y+b)^2 = b^2-4*a*c := by linear_combination 4*a*hh
    nlinarith only [h₁,sq_nonneg (2*a*y+b),H]

theorem Good.line {c d h k : ℝ} (ha : Good c d h k) (y : ℝ) :
    (-h*y-k)^2-1+c*y^2+d*y < 0 := by
  have hd : (d+2*h*k)^2 < 4*(c+h^2)*(k^2-1) := by linarith only [ha.2.2]
  by_contra! hn
  have hp := mul_nonpos_of_nonpos_of_nonneg ha.1.le hn
  nlinarith only [hp,hd,sq_nonneg (2*(c+h^2)*y + d+2*h*k)]

theorem Good.zeros {c d h k x y : ℝ} (ha : Good c d h k)
    (h₀ : vel (standard c d h k) (x,y) = 0) : (x=1 ∨ x= -1) ∧ y=0 := by
  rw [standard_vel] at h₀
  have h₁ : x^2-1+c*y^2+d*y = 0 := congrArg Prod.fst h₀
  have h₂ : y*(x+h*y+k) = 0 := congrArg Prod.snd h₀
  rcases mul_eq_zero.mp h₂ with h'|h'
  · subst y
    refine ⟨?_,rfl⟩
    rcases mul_eq_zero.mp (show (x-1)*(x+1) = 0 by nlinarith [h₁]) with ht|ht
    · left; linarith
    · right; linarith
  · rw [show x = -h*y-k by linarith] at h₁
    exact ((ha.line y).ne h₁).elim

theorem realize {c d h k : ℝ} (ha : Good c d h k) {M : Matrix2} (hM : determinant M < 0) :
    leftPair (standard c d h k) M ∈ domain := by
  refine ⟨?_,(neg_iff _).mpr ?_⟩
  · rintro ⟨x,y⟩ hz
    rw [vel_left] at hz
    have he : vel (standard c d h k) (x,y) = 0 := by
      by_contra hh
      exact nonzero_act hM.ne hh hz
    rw [det_left,standard_det]
    apply mul_neg_of_neg_of_pos hM
    obtain ⟨hx,rfl⟩ := ha.zeros he
    rcases hx with rfl|rfl <;> nlinarith only [ha.2.1]
  · rintro ⟨x,y⟩ hp
    rw [left_deriv,standard_leading]
    apply mul_neg_of_neg_of_pos hM
    by_cases h₀ : y = 0
    · have hx : x ≠ 0 := by rintro rfl; exact hp (by simp [h₀])
      simpa [h₀] using mul_pos (by norm_num : (0:ℝ)<2) (sq_pos_of_ne_zero hx)
    · have hq := mul_neg_of_neg_of_pos ha.1 (sq_pos_of_ne_zero h₀)
      nlinarith only [hq,sq_nonneg (x+h*y)]

theorem parameters {c d h k : ℝ} {M : Matrix2} (hM : determinant M < 0)
    (hf : leftPair (standard c d h k) M ∈ domain) : Good c d h k := by
  let f := leftPair (standard c d h k) M
  have hz (x y : ℝ) (h₁ : x^2-1+c*y^2+d*y = 0) (h₂ : y*(x+h*y+k) = 0) :
      (x,y) ∈ Chambers.zeros f := by
    change vel (leftPair _ _) _ = 0
    rw [vel_left,standard_vel,h₁,h₂]
    exact act_zero M
  have ha : c+h^2 < 0 := by
    have ht := (neg_iff _).mp hf.2 (-h,1) (by simp)
    rw [left_deriv,standard_leading] at ht
    have hh := (mul_neg_iff.mp ht).resolve_left (by rintro ⟨hh,_⟩; exact hM.not_gt hh)
    nlinarith only [hh.2]
  have hpos := hz 1 0 (by norm_num) (by simp)
  have hneg := hz (-1) 0 (by norm_num) (by simp)
  have hb : k^2 < 1 := by
    have h₁ := hf.1 _ hpos
    have h₂ := hf.1 _ hneg
    rw [det_left,standard_det] at h₁ h₂
    have hd := (mul_neg_iff.mp h₁).resolve_left (by rintro ⟨hh,_⟩; exact hM.not_gt hh)
    have he := (mul_neg_iff.mp h₂).resolve_left (by rintro ⟨hh,_⟩; exact hM.not_gt hh)
    have hh : 0 < (1+k)*(1-k) := mul_pos (by linarith only [hd.2]) (by linarith only [he.2])
    nlinarith only [hh]
  have hy : ∀ p ∈ Chambers.zeros f, p.2 = 0 := by
    obtain ⟨a,b,_,he⟩ := Set.ncard_eq_two.mp (count_zeros hf)
    intro p hp
    have he' : Chambers.zeros f = {a,b} := he
    rw [he'] at hpos hneg hp
    simp only [mem_insert_iff,mem_singleton_iff] at hpos hneg hp
    have hne : ((1,0):Plane) ≠ (-1,0) := by norm_num
    grind
  have hr : ∀ y : ℝ, (c+h^2)*y^2 + (d+2*h*k)*y + (k^2-1) ≠ 0 := by
    intro y hh
    have h₀ := hz (-h*y-k) y (by nlinarith only [hh]) (by ring)
    have he : y = 0 := hy _ h₀
    rw [he] at hh
    linarith only [hb,hh]
  refine ⟨ha,hb,?_⟩
  have ht := (quadratic ha).mp hr
  linarith only [ht]

private def basis (g : Coeff) : Matrix2 := ((g 3,g 9),(g 4,g 10))

private theorem basis_neg {g : Coeff} (hg : g ∈ domain) : determinant (basis g) < 0 := by
  have hh := (neg_iff g).mp hg.2 (1,0) (by simp)
  simp only [matrix,determinant,wedge] at hh
  unfold determinant basis wedge
  linarith only [hh]

private theorem solve {g : Coeff} (hg : g ∈ domain) (hp : vel g (1,0) = 0)
    (hq : vel g (-1,0) = 0) :
    ∃ c d h k : ℝ, g = leftPair (standard c d h k) (basis g) := by
  have hM := (basis_neg hg).ne
  let a := act (inv (basis g)) (g 5,g 11)
  let b := act (inv (basis g)) (g 2,g 8)
  have he : act (basis g) a = (g 5,g 11) := act_inv _ _ hM
  have hh : act (basis g) b = (g 2,g 8) := act_inv _ _ hM
  have hp₁ := congrArg Prod.fst hp
  have hp₂ := congrArg Prod.snd hp
  have hq₁ := congrArg Prod.fst hq
  have hq₂ := congrArg Prod.snd hq
  simp only [vel,hom,Prod.fst_zero,Prod.snd_zero] at hp₁ hp₂ hq₁ hq₂
  have h₀ : g 0 = -g 3 := by linarith only [hp₁,hq₁]
  have h₁ : g 1 = 0 := by linarith only [hp₁,hq₁]
  have h₆ : g 6 = -g 9 := by linarith only [hp₂,hq₂]
  have h₇ : g 7 = 0 := by linarith only [hp₂,hq₂]
  have h₅ : g 5 = g 3*a.1 + g 4*a.2 := congrArg Prod.fst he.symm
  have hB : g 11 = g 9*a.1 + g 10*a.2 := congrArg Prod.snd he.symm
  have h₂ : g 2 = g 3*b.1 + g 4*b.2 := congrArg Prod.fst hh.symm
  have h₈ : g 8 = g 9*b.1 + g 10*b.2 := congrArg Prod.snd hh.symm
  refine ⟨a.1,b.1,a.2,b.2,pair_inj ?_⟩
  funext z
  rw [leftPair_spec]
  ext <;> simp [pairH,hom,standard,basis,act,h₀,h₁,h₂,h₅,h₆,h₇,h₈,hB] <;> ring

theorem normal_form {f : Coeff} (_hi : ¬ badInfinity f)
    (hs : ∀ p, vel f p = 0 → det f p < 0) (hl : leadingTag f = -2) :
    ∃ (N : Matrix2) (u : Plane) (M : Matrix2) (c d h k : ℝ),
      0 < determinant N ∧ determinant M < 0 ∧
      c+h^2 < 0 ∧ k^2 < 1 ∧ (d+2*h*k)^2 < 4*(-c-h^2)*(1-k^2) ∧
      rightPair f N u = leftPair (standard c d h k) M := by
  have hf : f ∈ domain := ⟨hs,hl⟩
  obtain ⟨N,u,hN,hp,hq⟩ := placement hf
  have hg := right_closed hf hN u
  have hM := basis_neg hg
  obtain ⟨c,d,h,k,he⟩ := solve hg hp hq
  obtain ⟨ha,hb,hc⟩ := parameters hM (he ▸ hg)
  exact ⟨N,u,_,c,d,h,k,hN,hM,ha,hb,hc,he⟩

end Chambers.SaddleForm
