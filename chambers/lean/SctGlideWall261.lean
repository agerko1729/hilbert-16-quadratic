import SctGlideBox261

/-! The compact descent clears the exceptional
    damping ratio from every occupied germ reaching
    a regular wall of vanishing first coefficient. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Glide
open Node.Elliptic (Related)
variable {P : Base} {f : Coeff}

structure Wall (P : Base) : Prop where
  gap : Cut.FieldGap P
  side : P.d<0
  big : 0≤N P
  weak : P.first=0

theorem Wall.of_loose (v : P.Loose) (hz : P.z<0) (hn : 0≤N P) (hf : P.first=0) : Wall P:=by
  refine ⟨v.gap,lt_of_not_ge (fun hd=>?_ ),hn,hf⟩
  have ht:=(v.op.valid (neg_pos.mpr hz)).negative (neg_nonpos.mpr hd)
  rw [Base.op_first,hf,neg_zero] at ht
  exact lt_irrefl _ ht

theorem Wall.positive (h : Wall P) : 0<S P := by
  unfold S;exact sub_pos.mpr (by simpa only [neg_sq] using h.gap.2)
theorem Wall.near (h : Wall P) : ∀ᶠ Q in 𝓝 P,0<Q.first → chamber Q:=by
  have hs:=signs h.big h.gap.1 h.positive h.side h.weak
  filter_upwards [open_signs.eventually_mem hs,ca.continuousAt.eventually_const_lt h.gap.1,
    cs.continuousAt.eventually_const_lt h.positive,cd.continuousAt.eventually_lt_const h.side]
    with Q h₁ h₂ h₃ h₄ he
  exact ⟨h₁,h₂,h₃,h₄,he⟩

theorem Wall.closure (h : Wall P) (hf : ∃ᶠ Q in 𝓝 P,Own f Q ∧ 0<Q.first)
    (ho : (field f).cycles.encard=1) : Base.negativeAccess f:=by
  obtain ⟨σ,hσ,he⟩:=exists_between (show 0<hold S P from mul_pos (Real.exp_pos _) h.positive)
  obtain ⟨τ,hτ,ht⟩:=exists_between (show 0<hold negD P from mul_pos (Real.exp_pos _) (neg_pos.mpr h.side))
  let A:=P.a+1
  obtain ⟨δ,hd,hsi⟩:=collar (A:=A) hσ hτ
  have hnear : ∀ᶠ Q in 𝓝 P,Q.a<A ∧ Q.first<δ ∧ σ<hold S Q ∧ τ<hold negD Q := by
    filter_upwards [ca.continuousAt.eventually_lt_const (lt_add_one P.a),
      Base.cont_first.continuousAt.eventually_lt_const (h.weak.trans_lt hd),
      (cont_hold cs).continuousAt.eventually_const_lt he,
      (cont_hold (F:=negD) cd.neg).continuousAt.eventually_const_lt ht] with Q h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂,h₃,h₄⟩
  obtain ⟨Q,⟨hq,hp⟩,hv,ha,hd,he,ht⟩:=(hf.and_eventually (h.near.and hnear)).exists
  have hv:=hv hp
  rcases lt_or_ge (N Q) 0 with hn|hn
  · exact hv.result hn hq
  have hb : 1≤Q.a:=by unfold N at hn;linarith only [hn,SecWeak.Gap.bpos hv.gap]
  have hu : erase Q∈shell A σ τ δ (hold Base.first Q):=⟨⟨hn,hb,ha.le,he.le,ht.le,hp.le,rfl⟩,hd.le,le_rfl⟩
  exact evacuate hσ hτ (mul_pos (Real.exp_pos _) hp) hsi hu hq ho

theorem Wall.own (h : Wall P) (he : Own f P) (ho : (field f).cycles.encard=1) : Base.negativeAccess f:=by
  apply h.closure _ ho
  let L : ℝ→Base :=fun t : ℝ=>(((P.a,P.b),(P.h,P.d+t)),P.z)
  have hc : Continuous L:=by unfold L;fun_prop
  have h₀ : L 0=P:=by simp only [L,add_zero];rfl
  have hv : Tendsto L (𝓝[>] (0:ℝ)) (𝓝 P):=by rw [←h₀];exact (hc.tendsto _).mono_left nhdsWithin_le_nhds
  have hs : Safe P := ⟨he.2.2.sole.simple,he.2.2.inf,he.2.2.safe⟩
  apply hv.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin,hv.eventually h.near,hv.eventually (open_safe.eventually_mem hs),
    ((Base.contW.tendsto P).comp hv).eventually he.1.near] with t ht hn hc hr
  have hp : 0<(L t : Base).first:=by
    have he:=h.weak
    have hd : 0<P.a+3*P.b:=by have:=h.gap.1;have:=SecWeak.Gap.bpos h.gap;positivity
    change 0<SecWeak.ell P.a P.b P.h (P.d+t)
    unfold Base.first SecWeak.ell at he
    unfold SecWeak.ell;linarith only [he,mul_pos hd ht]
  exact ⟨⟨hr,(hn hp).gap,recover (hn hp).ready.2 hc.2.2 hr ho⟩,hp⟩

end Chambers.Sct.Glide
