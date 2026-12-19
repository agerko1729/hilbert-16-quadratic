import SkiesLineRamp261

/-! Endpoints of the line crossings in the normalized chart. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.LineBridge
open Chambers.Affine Chart Wheel Trine
def matrix (e:ℝ) : Matrix2 := ((1,0),(0,e))
def fit (e m A B C v:ℝ) : Data := ⟨2,A,B,C,v,e*m-A*(3*A+2*(v-B-C))⟩
def near (e:ℝ) := fit e (post.mix e e) 1 (1/2) e (3*e)
def far (e:ℝ) := fit (-e) (post.mix (-e) e) 1 (1/2) (3*e) e
def pair (z:Model) (e t:ℝ) := fit e (z.mix e t) ((3+z.d)/4) (-z.c*e) e ((3-z.d)/4)
def rangeOf : Set ℝ := Ioo 0 (1/12)
variable {A B C v m e t : ℝ} {z : Model} {b : Data}
theorem near_roots (h : e∈rangeOf) : (near e).Roots := by
  constructor <;> dsimp only [near,fit] <;> linarith only [h.1,h.2]
theorem far_roots (h : e∈rangeOf) : (far e).Roots := by
  constructor <;> dsimp only [far,fit] <;> linarith only [h.1,h.2]
theorem pair_roots (h : e∈rangeOf) (hc : -4≤z.c) (hb : z.c< -1) (hd : z.d^2=1) : (pair z e t).Roots := by
  rcases sq_eq_one_iff.mp hd with hd|hd <;> constructor <;> dsimp only [pair,fit] <;>
    linarith only [h.1,h.2,hd,mul_lt_mul_of_pos_right hb h.1,mul_le_mul_of_nonneg_right hc h.1.le]

theorem form_spec (hg : e≠0) (h : (fit e m A B C v).Roots) :
    (fit e m A B C v).F e=rect (2*(A*B+A*C+B*C-(A+B+C)*v)+e*m) (2*(A+B+C-v))
        (2*((A*B+A*C+B*C)*v-A*B*C)/e) 2 m (-2*A*B*C*v/e^2) e := by
  have hh : (fit e m A B C v).m/e=m := by unfold Data.m Data.N fit;field_simp;ring
  rw [Data.F,hh,(h.shape hg).rectangle]
  simp only [Data.row,FourRoots.Row.data,Duet.Hyper.Data.c,Duet.Hyper.Data.e,Duet.Hyper.Data.j,Duet.Hyper.Data.d,fit]
  congr 1 <;> ring
theorem near_spec (h : e∈rangeOf) : (near e).F e=post.ramp e e := by
  unfold near
  rw [form_spec h.1.ne' (near_roots h)]
  unfold Model.ramp Model.sl Model.w post
  congr 1 <;> dsimp <;> field_simp [h.1.ne'] <;> ring
theorem far_spec (h : e∈rangeOf) : (far e).F (-e)=post.ramp (-e) e := by
  unfold far
  rw [form_spec (neg_ne_zero.mpr h.1.ne') (far_roots h)]
  unfold Model.ramp Model.sl Model.w post
  congr 1 <;> dsimp <;> field_simp [h.1.ne'] <;> ring
theorem pair_spec (h : e∈rangeOf) (hh : z.h= -1) (hd : z.d^2=1) (hr : (pair z e t).Roots) :
    (pair z e t).F e=z.ramp e t := by
  unfold pair
  rw [form_spec h.1.ne' hr]
  unfold Model.ramp Model.sl Model.w
  rcases sq_eq_one_iff.mp hd with hd|hd <;> rw [hh,hd] <;> congr 1 <;> field_simp [h.1.ne'] <;> ring
theorem center_id (he : b.C=e) (hg : e≠0) : act (matrix e) b.q + 0=Model.seat e := by
  rw [b.zenith,he]
  simp [matrix,Model.seat,act,hg]
theorem arrive (hb : b.Roots) (he : b.C=e) (hg : e≠0) (hp : b.F e=z.ramp e t) (h : z.Call e t) :
    Hub 1 b ∧ Access (z.ramp e t) b.f ∧ tr b.f b.q=t := by
  have hh : Pushes (matrix e) 0 b.f (z.ramp e t) := hp ▸ hb.scale hg
  have hc := center_id he hg
  have hv := hh.sizes_eq b.q
  have ht := (hh.eigenvalues b.q).1
  rw [hc,h.2] at hv
  rw [hc,Model.clock] at ht
  exact ⟨⟨hb,hh.regular.mp h.1,hv⟩,Access.frame hh h.1,ht.symm⟩
end Chambers.Skies.Median.LineBridge