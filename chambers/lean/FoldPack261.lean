import HighPack261
import FoldLimit261
import FoldRaise261

/-! The two simple marks give coordinates which are continuous
through the fold as long as the rectangular parameter is nonzero. -/
open Set
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine Wheel
open Chart.Pair (Data Free)
variable (a : Chambers.Twin.Pair) (M : Matrix2) (i e : ℝ)

def lft := M.1.1*i-(a.frameOffset M e).1
def rgt := M.1.1*i+(a.frameOffset M e).1
def data := Chart.Pair.pack (a.dest M e) (a.lft M i e) (a.rgt M i e)
def basis := Chart.Pair.unscale (a.dest M e)

theorem marks :
    (a.img M e (-i,0)).1 = -(a.data M i e).A ∧ (a.img M e (i,0)).1 = (a.data M i e).B := by
  simp [img,act,data,Chart.Pair.pack,lft,rgt];ring

namespace Frame
variable {a M i e} (h : a.Frame M) (hi : i^2 = 1) (ho : 0 < M.1.1*i) (he : a.dest M e 6 ≠ 0)
include h hi ho he

theorem collect :
    let b := a.data M i e
    0 < b.A+b.B ∧ b.A ≠ 0 ∧ b.B ≠ 0 ∧ b.C < 0 ∧
    Pushes (a.basis M e) 0 b.F (a.dest M e) ∧
    act (a.basis M e) b.L+0 = a.img M e (-i,0) ∧ act (a.basis M e) b.R+0 = a.img M e (i,0) := by
  let b := a.data M i e
  let g := a.dest M e
  have hh := h.push e
  have hr := (h.chart e).1
  have h₁ : a.img M e (-i,0) ∈ zeros g := (frame_zeros hh _).mpr (a.root (by simpa using hi))
  have h₂ : a.img M e (i,0) ∈ zeros g := (frame_zeros hh _).mpr (a.root hi)
  obtain ⟨hl,hl'⟩ := hr.point h₁ he
  obtain ⟨hu,hu'⟩ := hr.point h₂ he
  obtain ⟨hL,hR⟩ := a.marks M i e
  rw [hL] at hl hl'
  rw [hR] at hu hu'
  have ht : 0 < b.A+b.B := by
    change 0 < a.lft M i e+a.rgt M i e
    unfold lft rgt;linarith only [ho]
  have hk : b.F = Chart.Pair.wrap g := Chart.Pair.unpack (zero_lt_one.trans (h.k _ _)).ne'
    (neg_ne_zero.mp hl) hu ht.ne' ((hr.root hl).mp (hl' ▸ h₁)) ((hr.root hu).mp (hu' ▸ h₂))
  have hc : b.C < 0 := by
    rw [←Data.id5,hk]
    exact mul_neg_of_neg_of_pos (h.c _ _) (sq_pos_of_ne_zero he)
  have hM : Pushes (a.basis M e) 0 b.F g := by rw [hk];exact Chart.Pair.push_wrap hr he
  exact ⟨ht,neg_ne_zero.mp hl,hu,hc,hM,
    (Chart.Pair.unscale_point g _).trans hl'.symm,(Chart.Pair.unscale_point g _).trans hu'.symm⟩

theorem surplus (he' : |a.β| < e) (hl : 0 < (a.data M i e).A) (hr : 0 < (a.data M i e).B) :
    0 < (a.data M i e).d ∧ 0 < (a.data M i e).D := by
  let b := a.data M i e
  obtain ⟨_,_,_,_,hM,hL,hR⟩ := h.collect hi ho he
  have hv := (hM.eigenvalues b.L).1
  have hw := (hM.eigenvalues b.R).1
  rw [hL,img,((h.push e).eigenvalues _).1] at hv
  rw [hR,img,((h.push e).eigenvalues _).1] at hw
  obtain ⟨h₁,h₂⟩ := b.rates hl.ne' hr.ne'
  rw [←h₁,←h₂,←hv,←hw]
  exact ⟨mul_pos (a.source he' (by simpa using hi)) hl,mul_pos (a.source he' hi) hr⟩

theorem classified_data (hg : a.Good) (hn : a.Without e)
    (q : Plane) (hq : vel (a.data M i e).F q = 0) :
    q = (a.data M i e).L ∨ q = (a.data M i e).R := by
  obtain ⟨_,_,_,_,hM,hL,hR⟩ := h.collect hi ho he
  obtain ⟨p,hp⟩ := surj_frame (h.push e) (act (a.basis M e) q+0)
  have hu := (frame_zeros hM q).mpr hq
  rw [hp] at hu
  obtain ⟨j,hj,rfl⟩ := a.classified hg hn ((frame_zeros (h.push e) _).mp hu)
  have hd (w : Plane) (hw : act (a.basis M e) q+0 = act (a.basis M e) w+0) : q = w := by
    have hh := congrArg (act (inv (a.basis M e))) (add_right_cancel hw)
    rwa [inv_act _ _ hM.nonsingular,inv_act _ _ hM.nonsingular] at hh
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hj.trans hi.symm) with rfl|rfl
  · exact .inr (hd _ (hp.trans hR.symm))
  exact .inl (hd _ (hp.trans hL.symm))

theorem data_good (hg : a.Good) (hn : a.Without e) (hf : Free (a.form e)) (ht : |a.β| < e)
    (hl : 0 < (a.data M i e).A) (hr : 0 < (a.data M i e).B) :
    (a.data M i e).Good ∧ Free (a.data M i e).F := by
  let b := a.data M i e
  obtain ⟨_,_,_,hc,hM,_,_⟩ := h.collect hi ho he
  have hk : Free b.F := ⟨hM.regular.mp ((h.push e).regular.mpr hf.1),(hf.2.push (h.push e)).push hM.inverse⟩
  have hh := b.realheight (simple_of_mem hk.1) hc (h.classified_data hi ho he hg hn)
  obtain ⟨hd,hD⟩ := h.surplus hi ho he ht hl hr
  exact ⟨⟨h.k _ _,hl,hr,hh,hd,hD⟩,hk⟩

end Frame
end Chambers.Twin.Pair
