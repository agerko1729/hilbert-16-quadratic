import HoldShield261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold
open Chambers.Affine Wheel Rich
variable {P:Base} {r:ℝ} {f:Coeff} {q:Plane}
theorem absence (h:Twin.Pair.Absent f q) : Twin.Pair.Absent (reverse f) (flipY q) := by
  have he:Pushes mirror2 0 (-(reverse f)) f:=by
    have hm:=mirror_push (-(reverse f))
    rwa [show reflect (-(reverse f))=f from reverse_twice _] at hm
  have hm:act mirror2 (flipY q)+0=q:=by ext <;>simp [act,mirror2,flipY]
  refine ⟨fun hf=>?_,fun ha=>h.none (hm ▸ ha.rev.push he)⟩
  apply Safe.rev
  apply Safe.pull he
  rw [hm]
  apply h.safe
  rw [Node.Focus,trace_jac,determinant_jac] at hf ⊢
  rwa [reverse_area,reverse_mark,neg_sq] at hf

theorem companion (h:Rich.Box P r) : ∃q,vel P.W q=0 ∧ 0<det P.W q ∧ q≠0 := by
  obtain ⟨z,hz,hr⟩:∃z:ℝ,z^2=1 ∧ z*r<0:=by
    rcases lt_or_gt_of_ne h.outer.slope with hb|hb
    · exact ⟨1,by norm_num,by linarith only [hb]⟩
    exact ⟨-1,by norm_num,by linarith only [hb]⟩
  let q:=second P z
  obtain ⟨_,hq,hy⟩:=h.outer.other hz
  have hj:=root_value h.pos h.disc.le hz
  have hv:=scale_live h.root h.surplus h.width hj
  have hp:0<z*q.2:=by
    have hs:=mul_pos_of_neg_of_neg hr (h.reverse hq hy).1
    exact pos_of_mul_pos_right (show 0<r^2*(z*q.2) from by linarith only [hs]) (sq_nonneg r)
  have hm:2*P.a*eigenRoot P z-P.h=z*Real.sqrt (D P):=by
    unfold eigenRoot; rw [mul_div_cancel₀ _ (mul_ne_zero (by norm_num) h.pos.ne')];ring
  have hd:det P.W q=Real.sqrt (D P)*(z*q.2):=by
    change det P.W (pole P (eigenRoot P z))=_
    rw [pole_sign hv hj,hm];unfold q second pole;dsimp;ring
  exact ⟨q,hq,hd.symm ▸ mul_pos (Real.sqrt_pos.mpr h.disc) hp,fun e=>hy (congrArg Prod.snd e)⟩
theorem opposite_tag (hl:leadingTag f=0) : leadingTag (reverse f)=0:=by
    have he:leadResultant (reverse f)=leadResultant f:=by
      simp [leadResultant,Binary.resultant,reverse,reflect];ring
    change (if leadResultant f<0 then _ else 0)=0 at hl
    change (if leadResultant (reverse f)<0 then _ else 0)=0
    rw [he];split_ifs at hl ⊢ <;> norm_num at *
theorem opposite_angle (ha:angularTag f=1) : angularTag (reverse f)=1:=by
    have he:Chambers.delta (reverse f)=Chambers.delta f:=by
      simp [Chambers.delta,Binary.delta,reverse,reflect];ring
    change (if 0<Chambers.delta (reverse f) then 3 else 1)=1
    rw [he];exact ha
theorem apex (h:Rich.Box P r) : Apex (reverse P.W) := by
  obtain ⟨hi,hl,ha⟩:=h.outer.angle
  have hin:¬badInfinity (reverse P.W):=reverse_infty (by rwa [reverse_twice])
  have htag:=opposite_tag hl
  have hang:=opposite_angle ha
  have hs:SimpleZeros (reverse P.W):=by
    intro p hz
    rw [←flipY_twice p] at hz ⊢
    rw [reverse_area];exact h.outer.simple _ ((reverse_zero _ _).mp hz)
  have hr:Rotor (reverse P.W):=by rw [←Base.op_eq];exact SecWeak.rotor ..
  have hd:0<det (reverse P.W) 0:=by rw [←Base.op_eq];exact (seen P.op).det
  have ht:tr (reverse P.W) 0=0:=by rw [←Base.op_eq];exact (SecWeak.origin ..).2.1
  refine ⟨hr,hd,ht,hin,htag,hang,hs,?_,?_⟩
  · intro p hz hb he
    have hn:flipY p≠0:=fun e=>he (by rw [←flipY_twice p,e,flipY_zero])
    rw [←flipY_twice p] at hz hb ⊢
    rw [reverse_area] at hb
    rw [reverse_mark]
    have hh:=(reverse_zero _ _).mp hz
    have ht:=h.last hh hb hn
    exact ⟨neg_pos.mpr ht,absence (h.vacant hh hb ht)⟩
  obtain ⟨q,hq,hj,hn⟩:=companion h
  have hv:flipY q≠0:=fun e=>hn (by rw [←flipY_twice q,e,flipY_zero])
  exact Node.Elliptic.same_testable hs hin hd hv ((reverse_zero _ _).mpr hq)
    (by rw [reverse_area];exact hj) (by rw [reverse_mark];exact neg_pos.mpr (h.last hq hj hn))
end Chambers.Sct.Hold