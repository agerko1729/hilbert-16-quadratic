import PorticoReturn261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
structure Chart (f:Coeff) (K:Set Plane) where
  X:Plane→ℝ
  Y:Plane→ℝ
  A:ℝ
  B:ℝ
  C:ℝ
  low:A<0
  high:0<C
  wind:B≠0
  active:C+A≠0
  cx:Continuous X
  cy:Continuous Y
  point:∀p∈K,Y p=1→X p≠0
  left:∃p∈K,X p<0 ∧ Y p=1
  right:∃p∈K,0<X p ∧ Y p=1
  rateX:∀z u,History f K z u→∀t,HasDerivAt (X ∘ z)
    (u t*(A*(X (z t))^2+(Y (z t)-1)*(B*X (z t)+C*(Y (z t)-1)-1))) t
  rateY:∀z u,History f K z u→∀t,HasDerivAt (Y ∘ z) (u t*X (z t)*Y (z t)) t
namespace Chart
variable (k:Chart f K) {z:ℝ→Plane} {u:ℝ→ℝ} (hz:History f K z u)
include hz in
lemma axis (h:k.Y (z t)=0):∀s,k.Y (z s)=0:=by
  let a:=fun t=>u t*k.X (z t)
  have hc:Continuous a:=hz.speed.mul (k.cx.comp hz.cont)
  intro s
  have he:=Barrier.linear_constant (u:=k.Y ∘ z) hc (k.rateY _ _ hz) s t
  rw [comp_apply,comp_apply,h,mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (Barrier.scale_pos _ _).ne'
lemma upper (hl:Carrier f K):∀p∈K,0≤k.Y p:=by
  intro p hp
  obtain ⟨q,hq,hm⟩:=hl.size.exists_isMinOn ⟨p,hp⟩ k.cy.continuousOn
  refine le_trans ?_ (hm hp)
  by_contra! he
  obtain ⟨z,u,hz,hq'⟩:=through hl hq
  let Y:=k.Y ∘ z
  let X:=k.X ∘ z
  have hj:Y 0<0:=by unfold Y;rw [comp_apply,hq'];exact he
  have hh:IsLocalMin Y 0:=Eventually.of_forall fun s=>by
    change k.Y (z 0)≤k.Y (z s);rw [hq'];exact hm (hz.path s)
  have hx:X 0=0:=by
    obtain hh:=hh.hasDerivAt_eq_zero (k.rateY _ _ hz 0)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hj.ne)).resolve_left (hz.pos _).ne'
  have hd:0<deriv X 0:=by
    rw [(k.rateX _ _ hz 0).deriv,show k.X (z 0)=0 from hx]
    have hv:k.Y (z 0)-1<0:=sub_neg.mpr (hj.trans zero_lt_one)
    simp only [zero_pow (by decide:2≠0),mul_zero,zero_add]
    exact mul_pos (hz.pos _) (mul_pos_of_neg_of_neg hv (sub_neg.mpr ((mul_neg_of_pos_of_neg k.high hv).trans zero_lt_one)))
  have ht:∀ᶠt in 𝓝[>] (0:ℝ),deriv Y t<0:=by
    filter_upwards [(rising_sign hd hx).1,((k.cy.comp hz.cont).continuousAt.eventually_lt_const hj).filter_mono nhdsWithin_le_nhds] with t ht hq
    rw [(k.rateY _ _ hz t).deriv];exact mul_neg_of_pos_of_neg (mul_pos (hz.pos _) ht) hq
  obtain ⟨r,hr,ha⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp ht
  have hb:StrictAntiOn Y (Icc 0 r):=strictAntiOn_of_deriv_neg (convex_Icc _ _) (k.cy.comp hz.cont).continuousOn (by
    rw [interior_Icc];exact ha)
  have hr':0<r:=hr
  have he:=hb (left_mem_Icc.mpr hr'.le) (right_mem_Icc.mpr hr'.le) hr'
  change k.Y (z r)<k.Y (z 0) at he
  exact he.not_ge (hq'.symm ▸ hm (hz.path r))
include hz in
lemma off (h:x<y):∃r∈Ioo x y,k.Y (z r)≠1:=by
  by_contra! hn
  obtain ⟨v,hv,hv'⟩:=exists_between h
  have hh:k.Y ∘ z=ᶠ[𝓝 v] fun _=>1:=(show ∀ᶠs in 𝓝 v,s∈Ioo x y from Ioo_mem_nhds hv hv').mono fun _ h=>hn _ h
  have he:=((k.rateY _ _ hz v).unique ((hasDerivAt_const v _).congr_of_eventuallyEq hh))
  have hu:=hn v ⟨hv,hv'⟩
  rw [hu,mul_one] at he
  exact k.point _ (hz.path _) hu ((mul_eq_zero.mp he).resolve_left (hz.pos _).ne')
end Chart
end Chambers.Portico
