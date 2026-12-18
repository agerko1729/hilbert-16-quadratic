import BinestLift261

/-! Exchange the two half-planes with simultaneous time reversal. -/
open Set
noncomputable section
namespace Chambers.Binest.Data
open Chambers.Affine
def swap (w : Data) : Data := ⟨w.q,w.B,w.Y,w.A,w.X⟩
def mirror (x : S) : S := (x.1.swap,x.2)
@[fun_prop] theorem swap_cont : Continuous swap := by unfold swap;fun_prop
theorem mirror_cont : Continuous mirror := by unfold mirror;fun_prop
def turnM : Matrix2 := ((-1,0),(0,-1))
variable (w : Data) {t : ℝ}

theorem flip (t : ℝ) : Pushes turnM 0 (-(w.F t)) (w.swap.F t) := by
  constructor
  · norm_num [turnM,determinant,wedge]
  intro p
  simp only [ext_apply,pairH,smul_zero,add_zero]
  ext <;> simp [form,Chart.rect,swap,act,turnM,hom,C,D,E,J] <;> ring

theorem swap_a : act turnM w.b+0 = w.swap.a := by ext <;> simp [act,turnM,swap,a,b,Chart.pt,div_neg]
theorem swap_b : act turnM w.a+0 = w.swap.b := by ext <;> simp [act,turnM,swap,a,b,Chart.pt,div_neg]
theorem swap_half : w.swap.half = w.half := by unfold half P swap;dsimp only;ring
theorem swap_left : w.swap.left = w.right := by rw [left,swap_half];unfold right rise fall swap;dsimp only;ring
theorem swap_right : w.swap.right = w.left := by rw [right,swap_half];unfold left rise fall swap;dsimp only;ring
theorem swap_swap : w.swap.swap = w := rfl

variable {w}
theorem Band.swap (h : w.Band t) : w.swap.Band t := by
  have ha := h.dual.bottom.rev.push (w.flip t)
  have hb := h.dual.top.rev.push (w.flip t)
  rw [swap_a] at ha
  rw [swap_b] at hb
  obtain ⟨hr,hh,ho⟩ := h.valid
  have he : w.swap.C = w.C := by unfold C Data.swap;dsimp only;ring
  refine ⟨⟨⟨hr.B,hr.A,hr.Y,hr.X,hr.R,hr.L⟩,?_,ho⟩,ha.showUp,hb.showUp⟩
  rw [region,he];exact hh

theorem swap_path {x y : S} (h : JoinedIn slab x y) : JoinedIn slab (mirror x) (mirror y) := by
  obtain ⟨γ,hγ⟩ := h
  exact ⟨γ.map mirror_cont,fun t => (hγ t).swap⟩

end Chambers.Binest.Data
