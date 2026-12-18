import CrowdSecHold261
/-! Positive saddle trace through the node. Raising the
angular coefficient reaches the transverse weak locus. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open SecPair.Base
variable {P Q : SecPair.Base} {f g : Coeff}

def Socket (f : Coeff) := ∃ P,Edge P ∧ Holds P f
theorem Socket.same (h : Socket f) (k : Socket g) : JoinedIn U f g := by
  obtain ⟨P,h,a⟩ := h
  obtain ⟨Q,k,b⟩ := k
  exact a.across b h k

theorem Socket.walk {F : ℝ → SecPair.Base} {a b : ℝ} (hF : Continuous F) (hab : a≤b)
    (ha : (F a).first<0) (hf : Carry (F a) f) (hb : 0≤(F b).first)
    (h : ∀ t∈Icc a b,Lobe (F t) ∧ 0<(F t).d ∧ ((F t).first<0 → Ready (F t))) : Socket f := by
  let S := Icc a b ∩ (first ∘ F) ⁻¹' Ici 0
  have hc := cont_first.comp hF
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_Ici.preimage hc)
  obtain ⟨t,⟨ht,ht'⟩,ht''⟩ := hS.exists_isLeast ⟨b,right_mem_Icc.mpr hab,hb⟩
  have ha' : a<t := ht.1.lt_of_ne (by rintro rfl;exact ha.not_ge ht')
  have h₁ : ∀ u∈Ico a t,(F u).first<0 := by
    intro u hu
    by_contra! hn
    exact hu.2.not_ge (ht'' ⟨⟨hu.1,hu.2.le.trans ht.2⟩,hn⟩)
  have hv : ∀ᶠ u in 𝓝[<] t,(F u).first<0 ∧ Carry (F u) f := by
    have he : ∀ u∈Ico a t,Ready (F u) := fun u hu =>
      (h u ⟨hu.1,hu.2.le.trans ht.2⟩).2.2 (h₁ _ hu)
    filter_upwards [Ioo_mem_nhdsLT ha'] with u hu
    have hh : u∈Ico a t := ⟨hu.1.le,hu.2⟩
    exact ⟨h₁ _ hh,(carry_line isPreconnected_Ico hF.continuousOn he ⟨le_rfl,ha'⟩ hh).mp hf⟩
  have he : Edge (F t) :=
    ⟨(h t ht).1,(h t ht).2.1,(le_of_tendsto ((hc.tendsto t).mono_left nhdsWithin_le_nhds)
      (hv.mono fun _ hu => hu.1.le)).antisymm ht'⟩
  exact ⟨_,he,he.limits (((hF.tendsto t).mono_left nhdsWithin_le_nhds).frequently hv.frequently)⟩


theorem Lobe.thin (w : Lobe P) : P.u<1 := by linarith only [w.peg,w.radial]
theorem Lobe.awake (w : Lobe P) (hr : 0<P.r) (hx : 0≤P.x) (hg : 2*P.u≤P.x^2) : 0<P.first := by
  have hu := w.up
  have ha := w.peg
  have h : 0<(1+P.u)*P.a-2*P.u*(1-P.a-P.u)+P.x^2 := by
    nlinarith only [hu,ha,hg,mul_pos hu ha]
  rw [first_formula,coef]
  positivity
theorem Lobe.chigh (w : Lobe P) : 0<P.C+P.x/2 := by
  nlinarith only [P.positive,P.radius,sq_pos_of_neg (sub_neg.mpr w.thin)]
theorem Lobe.metric_mono (w : Lobe P) (hu : Q.u=P.u) (hx : P.x≤Q.x) :
    P.C+P.x/2≤Q.C+Q.x/2 := by
  have he := Q.radius
  rw [hu] at he
  by_contra! hn
  have hh : 0<P.C-Q.C := by linarith only [hx,hn]
  have hz : 0<P.C+Q.C := by linarith only [hh,Q.positive]
  have hj : 0≤Q.C+Q.x/2 := by nlinarith only [he,Q.positive,sq_nonneg (P.u-1)]
  nlinarith only [he,P.radius,mul_pos hz (sub_pos.mpr hn),
    mul_nonneg (sub_nonneg.mpr hx) (add_nonneg w.chigh.le hj)]
theorem Carry.first_case (h : Carry P f) (hd : 0<P.d) (he : 0≤P.endTrace) : Socket f := by
  let w := h.choose
  have hn := h.ready.negative hd
  have hr := w.rightward hd hn.le
  let b := Real.sqrt (2*P.u)
  have hb : 0<b := Real.sqrt_pos.mpr (mul_pos (by norm_num) w.up)
  have hh : b^2=2*P.u := Real.sq_sqrt (mul_nonneg (by norm_num) w.up.le)
  have hab : P.x≤b := by
    by_contra! hy
    exact (w.awake hr (hb.trans hy).le (by nlinarith only [hb,hh,hy])).not_gt hn
  let F := fun t => make t P.u P.r P.a
  have hc : Continuous F := by unfold F make;fun_prop
  have h₀ : F P.x=P := make_self P
  have hw (t) (ht : t∈Icc P.x b) : Lobe (F t) := by
    refine ⟨?_,by rw [show (F t).a=P.a from make_a ..];exact w.peg,by rw [show (F t).a=P.a from make_a ..];exact w.radial⟩
    change t^2<4*P.u
    rcases le_total 0 t with ha|ha
    · nlinarith only [hh,w.up,ht.2,ha]
    nlinarith only [w.definite,ht.1,ha]
  have hpos := (hw b ⟨hab,le_rfl⟩).awake hr hb.le hh.ge
  refine Socket.walk hc hab (by rwa [h₀]) (by rwa [h₀]) hpos.le ?_
  intro t ht
  have hd' : P.d≤(F t).d := add_le_add_left ht.1 P.r
  have h₂ : P.C+P.x/2≤(F t).C+(F t).x/2 := w.metric_mono rfl ht.1
  have hk : 0≤(F t).endTrace := by
    unfold endTrace at he ⊢
    rw [show (F t).a=P.a from make_a ..,show (F t).u=P.u from rfl]
    linarith only [he,mul_le_mul h₂ hd' hd.le ((hw t ht).chigh.le)]
  exact ⟨hw t ht,hd.trans_le hd',fun hf=>⟨hw t ht,(hw t ht).case_one hf (hd.trans_le hd') hk⟩⟩
end Chambers.Fence.Crowd
