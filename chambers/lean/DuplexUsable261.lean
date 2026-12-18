import ShiftOne261
import DuplexWeak261

/-! Generic one-direction return tests only exclude exceptional
leading terms and can be applied along a whole trace shift. -/
open Set
noncomputable section
namespace Chambers.Node.Elliptic
open Chambers.Affine Chart
variable {f g : Coeff}

theorem Usable.leading (h : Usable f) (hv : Unfold.same g f) : Usable g := by
  obtain ⟨A,u,k,hA,hk,hr,ht⟩ := h
  let a := change A 0 g
  have hg : Pushes A 0 g a := change_spec _ _ _ hA.ne'
  have he : Unfold.same a k := by
    intro v
    rw [←act_inv _ v hA.ne',hg.boundary,hk.boundary,hv]
  obtain ⟨_,_,_,hc,hd,hj⟩ := same_lead he
  rw [hr.2.2.1] at hc
  rw [hr.2.2.2.1] at hd
  rw [hr.2.2.2.2] at hj
  have hh : a 10≠0 := hd.trans_ne one_ne_zero
  have hy : shear a=Id2 := by simp [Id2,shear,hd,hj]
  have hp : Pushes (shear a) (offset a) a (process a) := change_spec _ _ _ (shear_direct hh).ne'
  have hx : Unfold.same (process a) k := by
    intro v
    have h := hp.boundary v
    rw [hy,act_id,act_id,he] at h
    exact h
  obtain ⟨h₁,h₂,h₃,_⟩ := same_lead hx
  refine ⟨_,_,_,by rw [det_comp];exact mul_pos (shear_direct hh) hA,hg.comp hp,processed hh hc,?_⟩
  simpa only [Range,h₁,h₂,h₃] using ht

theorem Usable.clean_at (h : Usable f) {p : Plane}
    (he : vel f p=0) (ht : tr f p≠0) (hr : Tests.Robust f p) : Tests.Clean (field f) p := by
  obtain ⟨A,u,g,_,hp,hg,hq,hd,hp',hj,hm⟩ := h
  have hpolar : 1+2*g 3≠0 := by intro he;apply hp';linarith only [he]
  exact Tests.Clean.unpush hp (Tests.rect_clean hg hq hd hj hpolar hm
    (by rw [hp.forward,he,act_zero]) ((hp.eigenvalues p).1.trans_ne ht) (hr.push hp))
end Chambers.Node.Elliptic

namespace Chambers.Twin.Pair
open Chambers.Affine
variable {a : Pair} {e i : ℝ}

theorem Rider.step (h : a.Rider e i) (hr : Node.Elliptic.Usable (a.form e))
    (t : ℝ) (ht : a.precedes i t e) : a.form t∈U := by
  have hm : Unfold.same (a.form t) (a.form e) := by intro v;simp [form,hom]
  exact h.arrive ht ((hr.leading hm).clean_at (a.root h.sign) ht.2.1.ne' (h.robust ht))
end Chambers.Twin.Pair