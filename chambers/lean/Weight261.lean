import LineInvariant261
import WallMark261

/-! The auxiliary direction sign is nonzero whenever at least
two periodic orbits coexist. This includes the two-nest case. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Signs
open Chambers.Affine
variable {f : Coeff} {v : Plane}

def mate (f : Coeff) (m v : Plane) := act (adj (jac f m)) v

def aux (f : Coeff) (m v : Plane) := wedge v (hom f (mate f m v) 0)

def weight (f : Coeff) (m v : Plane) := turn f v * aux f m v

def strip (f : Coeff) : Prop := f 6=0 ∧ f 8=0 ∧ f 9=0 ∧ f 11=0

theorem strip.bound (h : strip f) (hf : f ∈ U) (h₁ : f 10 ≠ 0) :
    (field f).cycles.encard ≤ 1 := by
  have ha : Line.invariant f (0,-f 7/f 10) (1,0) := by
    refine ⟨by simp,fun t => ?_⟩
    simp [wedge,vel,hom,h.1,h.2.1,h.2.2.1,h.2.2.2]
    field_simp; ring
  exact ha.bound hf

theorem strip.unique (h : strip f) (hf : f ∈ U) :
    (field f).cycles.encard ≤ 1 := by
  let z : Coeff := ![0,0,0,0,0,0,0,0,0,0,1,0]
  obtain ⟨t,⟨hg,he⟩,hh⟩ := ((Line.perturb f z hf).and (Line.generic (f 10))).exists
  have ht : strip (f+t • z) := by simpa [strip,z] using h
  rw [←he]
  exact ht.bound hg (by simpa [z] using hh)

theorem mate_vel (hz : vel f 0 = 0) (he : aux f 0 v = 0) (t : ℝ) :
    wedge v (vel f (t • mate f 0 v)) = 0 := by
  have hh : wedge v (act (jac f 0) (mate f 0 v)) = 0 := by
    simp [mate,act,adj,wedge]; ring
  have hp := Wall.along f 0 (mate f 0 v) t
  rw [hz,zero_add,zero_add] at hp
  rw [hp]
  unfold aux at he
  simp [wedge] at he hh ⊢
  linear_combination t*hh + t^2*he

theorem aux_ne (hf : f ∈ U) (hz : vel f 0 = 0) (hc : CW f 0)
    (hk : 1 < (field f).cycles.encard) (hv : v ≠ 0) (ha : ang f v = 0) :
    aux f 0 v ≠ 0 := by
  intro he
  let M : Matrix2 := (v,mate f 0 v)
  have hn : determinant M ≠ 0 := by
    have h : determinant M = -wedge v (act (jac f 0) v) := by
      simp [M,determinant,mate,adj,act,wedge]; ring
    rw [h]
    exact neg_ne_zero.mpr (hc v hv).ne
  let g := change (inv M) 0 f
  have hh : Pushes (inv M) 0 f g := change_spec _ _ _ (inv_nondegenerate M hn)
  have hx : act (inv M) v = (1,0) := by
    have := inv_act M (p:=(1,0)) hn
    have h : act M (1,0) = v := by simp [act,M]
    rwa [h] at this
  have hy : act (inv M) (mate f 0 v) = (0,1) := by
    have := inv_act M (p:=(0,1)) hn
    have h : act M (0,1) = mate f 0 v := by simp [act,M]
    rwa [h] at this
  have hs (t : ℝ) : (vel g (0,t)).2 = 0 := by
    have h : act (inv M) (t • mate f 0 v)+0 = (0,t) := by
      rw [act_scale,hy,add_zero]
      ext <;> simp
    have ht : wedge (act (inv M) v) (vel g (0,t)) = 0 := by
      rw [←h,hh.forward,act_wedge,mate_vel hz he,mul_zero]
    simpa [hx,wedge] using ht
  have ht := hh.angular v
  rw [hx,ha,mul_zero] at ht
  have h₀ := hs 0
  have h₁ := hs 1
  have h₂ := hs (-1)
  simp [ang,vel,hom] at ht h₀ h₁ h₂
  have hg : strip g := ⟨by linarith,by linarith,ht,by linarith⟩
  rw [hh.conjugacy.cycle_count] at hk
  exact hk.not_ge (hg.unique (hh.regular.mpr hf))

end Chambers.Signs
