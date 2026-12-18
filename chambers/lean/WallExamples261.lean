import WallBirth261

open Set
noncomputable section
namespace Chambers.Wall
open Affine Sector
variable {f : Coeff} {e : Plane}

structure Lone (f : Coeff) (e : Plane) : Prop where
  root : ang f e = 0
  saddle : 0 < pole f e
  unique : ∀ v, ang f v = 0 → 0 < pole f v → ∃ t : ℝ, t ≠ 0 ∧ v = t • e

theorem Lone.found (h : Lone f e) (hne : rot (arg f) e ≠ 0) {k : Bool}
    (hk : 0 < rot (arg f) e ↔ k = true) : stable true (arg f) ∧ (rise (arg f) ↔ k = true) := by
  constructor
  · intro v hv hp
    obtain ⟨t,ht,rfl⟩ := h.unique _ hv hp
    rw [rot_scale]
    exact mul_ne_zero (pow_ne_zero _ ht) hne
  constructor
  · rintro ⟨v,hv,hp,hg⟩
    obtain ⟨t,_,rfl⟩ := h.unique _ hv hp
    rw [rot_scale] at hg
    exact hk.mp (pos_of_mul_pos_right hg (sq_nonneg _))
  exact fun h' => ⟨e,h.root,h.saddle,hk.mpr h'⟩

theorem classified {q r s : ℝ} (he : ∀ v, ang f v = (v.1-q*v.2)*(v.1-r*v.2)*(v.1-s*v.2))
    (hq : 0 < pole f (q,1)) (hr : pole f (r,1) < 0) (hs : pole f (s,1) < 0) : Lone f (q,1) := by
  refine ⟨by rw [he]; simp,hq,?_⟩
  intro v ha hb
  rw [he] at ha
  have hv : v.2 ≠ 0 := by
    intro hc
    have he : v.1 = 0 := by simpa [hc] using ha
    simp [pole,turn,he,hc] at hb
  have hd (r : ℝ) (h : v.1 = r*v.2) : v = v.2 • (r,1) :=
    Prod.ext (by simpa [mul_comm] using h) (by simp)
  have hn (r : ℝ) (hr : pole f (r,1) < 0) (he : v.1 = r*v.2) : False := by
    rw [hd r he,scale_p] at hb
    exact hb.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hr.le)
  simp only [mul_eq_zero,sub_eq_zero] at ha
  rcases ha with (ha|ha)|ha
  · exact ⟨_,hv,hd q ha⟩
  · exact (hn _ hr ha).elim
  exact (hn _ hs ha).elim

theorem row5 : result 1 1 false false := by
  apply sec Double.Witness.row5 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num

theorem row16 : result 1 1 true false := by
  apply sec Double.Witness.row16 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num

theorem row14 : result (-1) 3 true false := by
  apply sec Double.Witness.row14 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro _
  have h : Lone (Double.secant 4 28 13 10) (-7,1) := by
    apply classified (r:=-4) (s:=1)
    · intro v; simp [ang,hom,Double.secant]; ring
    all_goals norm_num [pole,turn,radial,hom,Double.secant]
  exact h.found (by norm_num [rot,arg,jac,Double.secant,act,wedge])
    (by norm_num [rot,arg,jac,Double.secant,act,wedge])

theorem row15 : result (-1) 3 false true := by
  apply sec Double.Witness.row15 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro _
  have h : Lone (Double.secant 3 (-32) (-39) 3) (4,1) := by
    apply classified (r:=-8) (s:=1)
    · intro v; simp [ang,hom,Double.secant]; ring
    all_goals norm_num [pole,turn,radial,hom,Double.secant]
  exact h.found (by norm_num [rot,arg,jac,Double.secant,act,wedge])
    (by norm_num [rot,arg,jac,Double.secant,act,wedge])

theorem row17 : result (-1) 3 false false := by
  apply sec Double.Witness.row17 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro _
  have h : Lone (Double.secant 89 (-96) 27 21) (-12,1) := by
    apply classified (r:=-8) (s:=-1)
    · intro v; simp [ang,hom,Double.secant]; ring
    all_goals norm_num [pole,turn,radial,hom,Double.secant]
  exact h.found (by norm_num [rot,arg,jac,Double.secant,act,wedge])
    (by norm_num [rot,arg,jac,Double.secant,act,wedge])

end Chambers.Wall
