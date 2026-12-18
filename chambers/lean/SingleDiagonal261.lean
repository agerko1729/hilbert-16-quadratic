import SingleTime261
open Set
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine
variable {a b : Pair} {c d e t : ℝ} {M : Matrix2} {s : Plane}
def stretch (a : Pair) (c d : ℝ) : Pair := ⟨c*a.g/d,c*d*a.v,a.ρ,a.μ/d,c*a.β,c*a.c/d⟩
def diag (d : ℝ) : Matrix2 := ((1,0),(0,d))
theorem stretch_frame (hd : d≠0) (a : Pair) (c e : ℝ) :
    Pushes (diag d) 0 (c • a.form e) ((a.stretch c d).form (c*e)) := by
  constructor
  · simpa [diag,determinant,wedge] using hd
  intro z;ext <;>simp [diag,pairH,hom,ext_apply,act,form,stretch] <;>field_simp
theorem pull_form (h : a.form e=b.form t) (hg : a.g≠0) : a=b := by
  have h₁ := congrFun h 4
  have h₂ := congrFun h 9
  have h₃ := congrFun h 2
  have h₄ := congrFun h 5
  have h₅ := congrFun h 10
  have h₆ := congrFun h 11
  simp [form] at h₁ h₂ h₃ h₄ h₅ h₆
  rw [←h₁] at h₃ h₄
  have hρ := mul_left_cancel₀ hg h₃
  have hμ := mul_left_cancel₀ hg h₄
  cases a;cases b;congr 1

theorem rigid (h : Pushes M s (c • a.form e) (b.form t)) (hc : 0<c) (ha : a.Good) (hb : b.Good)
    (hm : act M (1,0)+s=(1,0)) (hn : act M (-1,0)+s=(-1,0)) :
    ∃d:ℝ,0<d ∧ b=a.stretch c d := by
  have hp := congrArg Prod.fst hm
  have hq := congrArg Prod.fst hn
  have hr := congrArg Prod.snd hm
  have ht := congrArg Prod.snd hn
  simp [act] at hp hq hr ht
  have hs : s=0 := Prod.ext (by change s.1=0;linarith only [hp,hq]) (by change s.2=0;linarith only [hr,ht])
  have hu : M.1=(1,0) := Prod.ext (by linarith only [hp,hq]) (by linarith only [hr,ht])
  have hj := h.forward 0
  rw [act_zero,hs,add_zero] at hj
  simp [vel,hom,form,act,hu] at hj
  have hv : M.2.1=0 := by
    simpa [hc.ne',ha.2.1.ne'] using hj.1
  have hd : 0<M.2.2 := pos_of_mul_pos_left (by linarith only [hj.2,hb.2.1]) (mul_pos hc ha.2.1).le
  have he : M=diag M.2.2 := Prod.ext hu (Prod.ext hv rfl)
  rw [he,hs] at h
  exact ⟨_,hd,pull_form (h.unique (stretch_frame hd.ne' a c e)) hb.1.ne'⟩

theorem stretch_criterion (a : Pair) (c d : ℝ) (hd : d≠0) :
    (a.stretch c d).criterion = c^2/d*a.criterion := by unfold criterion stretch;dsimp;field_simp
end Chambers.Twin.Pair