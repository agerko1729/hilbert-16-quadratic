import ReedSill261

/-! In the split three-direction sink chart the
    opposite critical ordinate lies strictly between
    the second damping zero and the pole. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
variable {p:Params}
structure High (p:Params):Prop where
  mode:p.indefinite
  bound:Bounds p
  tall:1+2*p.q<p.A

def mass (p:Params) (y:ℝ):=2*p.C*y^4-p.e*y^3+c₁ p*y-2*c₂ p
theorem mass_eq (p:Params) (h:y≠0):mass p y=(-y)^3*Confinement.slope p (-y):=by
  unfold mass Confinement.slope;field_simp;ring
namespace High
variable (h:High p)
include h
theorem range:p.saddleRange:=p.saddleRange_of_cases (.inl h.mode)
theorem signs:p.e<0 ∧ 0<c₁ p ∧ 0<c₂ p:=by
  have hp:=estimates _ h.bound
  exact ⟨hp.1,hp.2.2⟩
theorem rise:StrictMonoOn (mass p) (Ici 0):=by
  intro x hx y _ hxy
  have h₁:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy.le 4) h.mode.2.1.le
  have h₂:=mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hx hxy.le 3) h.signs.1.le
  have hh:=mul_lt_mul_of_pos_left hxy h.signs.2.1
  unfold mass;linarith only [h₁,h₂,hh]
theorem near:2*c₂ p<c₁ p:=by
  have hq:=h.mode.2.2.1
  have ht:0<p.t:=by unfold Params.t;positivity
  have hh:2*p.q*p.A*p.t<p.A-1:=by
    rw [Params.t,←div_eq_mul_inv,div_lt_iff₀ (by positivity)]
    linarith only [h.tall,h.bound.1.2.1]
  unfold c₁ c₂;linarith only [mul_lt_mul_of_pos_right hh (mul_pos h.mode.1 ht)]
theorem crossing:∃ y∈Ioo 0 1,mass p y=0:=by
  have he:mass p 0<0:=by unfold mass;linarith only [h.signs.2.2]
  have hf:0<mass p 1:=by unfold mass;linarith only [h.signs.1,h.mode.2.1,h.near]
  have hc:Continuous (mass p):=by unfold mass;fun_prop
  exact intermediate_value_Ioo zero_le_one hc.continuousOn ⟨he,hf⟩
end High
structure Turn (p:Params) (y:ℝ):Prop extends High p where
  window:y∈Ioo (-1) 0
  eq:mass p (-y)=0
theorem High.turn (h:High p):∃ y,Turn p y:=by
  obtain ⟨y,hy,he⟩:=h.crossing
  exact ⟨-y,h,⟨neg_lt_neg hy.2,neg_neg_of_pos hy.1⟩,by rwa [neg_neg]⟩
namespace Turn
variable (h:Turn p y)
include h
theorem left (hx:x<y):Confinement.slope p x<0:=by
  have hw:=hx.trans h.window.2
  have hh:=h.toHigh.rise (neg_pos.mpr h.window.2).le (neg_pos.mpr hw).le (neg_lt_neg hx)
  rw [h.eq,mass_eq p (neg_ne_zero.mpr hw.ne),neg_neg] at hh
  exact neg_of_mul_pos_right hh ((show Odd 3 by norm_num).pow_neg hw).le
theorem right (hx:x∈Ioo y 0):0<Confinement.slope p x:=by
  have hh:=h.toHigh.rise (neg_pos.mpr hx.2).le (neg_pos.mpr h.window.2).le (neg_lt_neg hx.1)
  rw [h.eq,mass_eq p (neg_ne_zero.mpr hx.2.ne),neg_neg] at hh
  exact pos_of_mul_neg_right hh ((show Odd 3 by norm_num).pow_neg hx.2).le
theorem down:StrictAntiOn p.R (Iic y):=by
  apply strictAntiOn_of_deriv_neg (convex_Iic y) (fun t ht=>(slope_deriv p (lt_of_le_of_lt ht h.window.2).ne).continuousAt.continuousWithinAt)
  intro t ht;rw [interior_Iic] at ht
  rw [(slope_deriv p (lt_trans ht h.window.2).ne).deriv];exact h.left ht
theorem up:StrictMonoOn p.R (Ico y 0):=by
  apply strictMonoOn_of_deriv_pos (convex_Ico y 0) (fun t ht=>(slope_deriv p ht.2.ne).continuousAt.continuousWithinAt)
  intro t ht;rw [interior_Ico] at ht
  rw [(slope_deriv p ht.2.ne).deriv];exact h.right ht
theorem floor (hx:x<0):p.R y≤p.R x:=(le_total x y).elim (fun he=>h.down.antitoneOn (show x∈Iic y from he) (show y≤y from le_rfl) he)
  (fun he=>h.up.monotoneOn ⟨le_rfl,h.window.2⟩ ⟨he,hx⟩ he)
end Turn
theorem High.low (h:High p) (hx:x≤ -1):0<p.R x:=by
  obtain ⟨y,hy⟩:=h.turn
  have hA:=h.mode.1
  have hβ:0<p.β:=(mul_pos (add_pos one_pos hA) h.bound.1.2.2.2).trans_le h.bound.2.2.2
  exact ((div_pos_iff_of_pos_right (add_pos one_pos hA)).mp hβ).trans_le
    (hy.down.antitoneOn (hx.trans hy.window.1.le) hy.window.1.le hx)
theorem High.height (h:High (decode v)) (hm:vel (F v) m=0): -1<m.2:=by
  by_contra! he
  exact (h.low he).ne' (null h.mode hm).2

end Chambers.Sct.Jump.Shoal
