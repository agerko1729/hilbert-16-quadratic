import TieIndex261
import TieSwap261
open Set
noncomputable section
namespace Chambers.Tie
open Chambers.Affine Chambers.Signs
variable {f g : Coeff} {M : Matrix2} {u v : Plane}

def nodes (f : Coeff) := ∀ v, root f v → Sector.pole f v < 0

theorem nodes.push (h : nodes f) (he : Pushes M 0 f g) : nodes g := by
  intro v hv
  have hi : Pushes (inv M) 0 g f := by simpa [act_zero] using he.inverse
  have hh := h _ (root_push hi hv)
  obtain ⟨s,hs,hu,_⟩ := transfer hi hv
  rw [hu] at hh
  exact neg_of_mul_neg_right hh (sq_nonneg _)

def sym (f : Coeff) : Sym := ⟨f 4,f 1,f 2,f 7,f 8⟩

theorem symmetric (hz : vel g 0 = 0) (ha : unit g (1,0)) (hb : unit g (0,1))
    (he : ratio g (1,0) = ratio g (0,1)) : g = (sym g).make := by
  rw [ha.formula,hb.formula] at he
  have h₁ := ha.2
  have h₂ := hb.2
  simp [hom,vel,Prod.ext_iff] at hz h₁ h₂
  simp [tr] at he
  funext i
  fin_cases i <;> simp [Sym.make,sym] <;> linarith

theorem Sym.negative (p : Sym) (h : nodes p.make) : p.t < -1 := by
  have ha := h (1,0) (by simp [root,ang,hom,Sym.make])
  have hb := h (1,1) (by simp [root,ang,hom,Sym.make]; ring)
  simp [Sector.pole,turn,radial,hom,Sym.make] at ha hb
  by_contra! he
  nlinarith [mul_nonneg (show 0≤1-p.t by linarith) (show 0≤1+p.t by linarith)]

theorem unit.root (h : unit f u) : Signs.root f u := by
  refine ⟨h.1,?_⟩
  change wedge u (hom f u 0)=0
  rw [h.2,spin_same]

theorem units (hf : f ∈ U) (hw : wide f 0) (hn : nodes f)
    (hu : unit f u) (hv : unit f v) (hx : wedge u v ≠ 0)
    (hy : 0 < weight f 0 u * weight f 0 v) : ratio f u ≠ ratio f v := by
  intro he
  let A : Matrix2 := (u,v)
  have hA : determinant A ≠ 0 := hx
  let M := inv A
  let g := change M 0 f
  have hh : Pushes M 0 f g := change_spec _ _ _ (inv_nondegenerate A hA)
  have h₁ : act M u = (1,0) := by
    have ht : act A (1,0) = u := by simp [A,act]
    rw [←ht,inv_act A _ hA]
  have h₂ : act M v = (0,1) := by
    have ht : act A (0,1) = v := by simp [A,act]
    rw [←ht,inv_act A _ hA]
  have hh' := hh.sizes_eq 0
  rw [act_zero,add_zero] at hh'
  have ho : wide g 0 := by unfold wide at hw ⊢; rwa [←hh']
  have hs : g = (sym g).make := symmetric (occupied_focus ho.occ).1
    (h₁ ▸ unit_push hh hu) (h₂ ▸ unit_push hh hv)
    (by rw [←h₁,←h₂,ratio_push hh hu,ratio_push hh hv,he])
  obtain ⟨a,ha,_,h₃⟩ := transfer hh hu.root
  obtain ⟨b,hb,_,h₄⟩ := transfer hh hv.root
  have hp : 0 < weight g 0 (1,0) * weight g 0 (0,1) := by
    rw [←h₁,←h₂,h₃,h₄]
    have hpos := mul_pos (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero hh.nonsingular)) hy
    convert hpos using 1 <;> ring
  have hi := hn.push hh
  have hg := hh.regular.mpr hf
  rw [hs] at hi hg hp ho
  exact (sym g).bound ((sym g).negative hi) hg hp ho

theorem unequal (hf : f ∈ U) (hw : wide f 0) (hn : nodes f)
    (hu : root f u) (hv : root f v) (hx : wedge u v ≠ 0)
    (hy : 0 < weight f 0 u * weight f 0 v) : ratio f u ≠ ratio f v := by
  obtain ⟨a,ha,hu'⟩ := choose_unit hu (regular_of_mem hf)
  obtain ⟨b,hb,hv'⟩ := choose_unit hv (regular_of_mem hf)
  have hh : wedge (a • u) (b • v) ≠ 0 := by
    rw [scale_w]; exact mul_ne_zero (mul_ne_zero ha hb) hx
  have ht : 0 < weight f 0 (a • u) * weight f 0 (b • v) := by
    rw [scale_weight,scale_weight,mul_mul_mul_comm]
    exact mul_pos (by positivity) hy
  simpa only [ratio_scale ha,ratio_scale hb] using units hf hw hn hu' hv' hh ht

end Chambers.Tie
