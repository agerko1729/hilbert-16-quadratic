import PorticoPressure261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
variable {V W:Plane→Plane} {d:Coeff}
lemma drag_add (hV:ContDiff ℝ 1 V) (hW:ContDiff ℝ 1 W) (x:ℝ):
    drag f (fun p=>V p+x • W p) p=drag f V p+x • drag f W p:=by
  have hd:=((hV.differentiable one_ne_zero p).hasFDerivAt.fun_add
    ((hW.differentiable one_ne_zero p).hasFDerivAt.const_smul x)).fderiv
  change fderiv ℝ (fun p=>V p+x • W p) p=_ at hd
  unfold drag
  dsimp only
  rw [hd,act_add,act_scale]
  change _+_-(fderiv ℝ V p _+x • fderiv ℝ W p _)=_
  rw [smul_sub];abel
lemma drag_eq (h:V=ᶠ[𝓝 p] W):drag f V p=drag f W p:=by
  unfold drag;rw [h.self_of_nhds,h.fderiv_eq]
lemma bump (h:K.Finite) (hn:p∉K):∃u:Plane→ℝ,ContDiff ℝ 1 u ∧ (∀ᶠq in 𝓝 p,u q=1) ∧ ∀q∈K,∀ᶠw in 𝓝 q,u w=0:=by
  let D:=fun q=>Affine.sq (q-p)
  have hd:ContDiff ℝ 1 D:=by unfold D Affine.sq;fun_prop
  have he:∀ᶠx in 𝓝 (0:ℝ),∀q∈K,x<D q:=h.isCompact.eventually_forall_of_forall_eventually fun q hq=>
    continuousAt_fst.eventually_lt (hd.continuous.continuousAt.comp continuousAt_snd)
      (sq_pos (sub_ne_zero.mpr (fun he=>hn (he ▸ hq))))
  obtain ⟨x,hx,he⟩:=((eventually_mem_nhdsWithin (s:=Ioi (0:ℝ))).and (he.filter_mono nhdsWithin_le_nhds)).exists
  change 0<x at hx
  let A:=fun q=>block (x-D q)
  let B:=fun q=>block (D q-x/2)
  have ha:ContDiff ℝ 1 A:=block_smooth.comp (contDiff_const.sub hd)
  have hb:ContDiff ℝ 1 B:=block_smooth.comp (hd.sub contDiff_const)
  have ht (q):A q+B q≠0:=by
    rcases lt_or_ge (D q) x with h|h
    · exact (add_pos_of_pos_of_nonneg (block_pos (sub_pos.mpr h)) (block_nonneg _)).ne'
    exact (add_pos_of_nonneg_of_pos (block_nonneg _) (block_pos (by linarith:0<D q-x/2))).ne'
  refine ⟨fun q=>A q/(A q+B q),ha.div (ha.add hb) ht,?_,?_⟩
  · have hi:D p<x/2:=by simp [D,Affine.sq];linarith
    filter_upwards [hd.continuous.continuousAt.eventually_lt_const hi] with q hq
    have hv:B q=0:=block_zero (sub_nonpos.mpr hq.le)
    have ha:=ht q;rw [hv,add_zero] at ha ⊢;exact div_self ha
  intro q hq
  filter_upwards [hd.continuous.continuousAt.eventually_const_lt (he _ hq)] with z hz
  rw [show A z=0 from block_zero (sub_nonpos.mpr hz.le),zero_div]
lemma prescribe (h:vel f p=0→det f p≠0):∃V:Plane→Plane,ContDiff ℝ 1 V ∧ drag f V p=w:=by
  by_cases he:vel f p=0
  · refine ⟨fun _=>act (inv (jac f p)) w,contDiff_const,?_⟩
    simp only [drag,he,map_zero,sub_zero,act_inv _ _ ((lead_det ..).trans_ne (h he))]
  let u:=vel f p
  let a:=fun q:Plane=>wedge (q-p) (perp u)/Affine.sq u
  let V:=fun q:Plane=>a q • (-w)
  have hv:ContDiff ℝ 1 V:=by unfold V a wedge;fun_prop
  have ht (t:ℝ):V (p+t • u)=t • (-w):=by
    unfold V a;rw [add_sub_cancel_left,wedge_scale₁,wedge_perp,mul_div_cancel_right₀ _ (sq_pos he).ne']
  have hp:V p=0:=by simpa using ht 0
  have hD:=directional (hv.differentiable one_ne_zero p) u
  simp_rw [ht] at hD
  have hh:=hD.unique ((hasDerivAt_id' (0:ℝ)).smul_const (-w))
  refine ⟨V,hv,?_⟩
  unfold drag;rw [hp,act_zero,hh];simp
theorem tune (h:K.Finite) (w:Plane→Plane) (hf:SimpleZeros f):
    ∃V:Plane→Plane,ContDiff ℝ 1 V ∧ ∀p∈K,drag f V p=w p:=by
  induction K,h using Set.Finite.induction_on with
  | empty=>exact ⟨0,contDiff_const,by simp⟩
  | @insert p K hn h ih=>
    obtain ⟨V,hV,ha⟩:=ih
    obtain ⟨W,hW,hb⟩:=prescribe (w:=w p) (hf p)
    obtain ⟨u,hu,he,hr⟩:=bump h hn
    refine ⟨fun q=>u q • W q+(1-u q) • V q,(hu.smul hW).add ((contDiff_const.sub hu).smul hV),?_⟩
    rintro q (rfl|hq)
    · apply Eq.trans (drag_eq ?_) hb
      filter_upwards [he] with x hx; simp [hx]
    apply Eq.trans (drag_eq ?_) (ha q hq)
    filter_upwards [hr q hq] with x hx;simp [hx]
end Chambers.Portico
