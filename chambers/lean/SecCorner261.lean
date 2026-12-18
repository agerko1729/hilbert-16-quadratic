import SecCaseOne261

/-! Transfer to a first boundary point and a short
vertical bypass near a slice with identically zero
saddle trace. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecPair.Base
open Wheel
variable {P Q : Base} {f : Coeff} {t a b : ℝ}

theorem reaches_boundary {S : Set ℝ} (hab : a≤b) (ha : a∈S) (hb : b∉S)
    (hs : ∀ t∈Icc a b,t∈S → S∈𝓝 t) : ∃ t∈Ioc a b,t∉S ∧ Ico a t ⊆ S := by
  have hc : IsCompact (Icc a b ∩ (interior S)ᶜ) := isCompact_Icc.inter_right isOpen_interior.isClosed_compl
  obtain ⟨t,⟨ht,ht'⟩,ht''⟩ := hc.exists_isLeast
    ⟨b,right_mem_Icc.mpr hab,fun he => hb (interior_subset he)⟩
  have hm : t∉S := fun h => ht' (mem_interior_iff_mem_nhds.mpr (hs t ht h))
  refine ⟨t,⟨ht.1.lt_of_ne (by rintro rfl;exact hm ha),ht.2⟩,hm,?_⟩
  intro u hu
  by_contra hn
  exact hu.2.not_ge (ht'' ⟨⟨hu.1,hu.2.le.trans ht.2⟩,fun he => hn (interior_subset he)⟩)

theorem travel {F : ℝ → Base} (ha : a<b) (hc : ∀ t∈Icc a b,ContinuousAt F t)
    (hh : ∀ t∈Ico a b,(F t).Ready) (hf : (F a).Carry f) :
    ∀ᶠ t in 𝓝[<] b, (F t).Carry f := by
  filter_upwards [Ioo_mem_nhdsLT ha] with t ht
  have hv : ContinuousOn F (Ico a b) := fun x hx => (hc x ⟨hx.1,hx.2.le⟩).continuousWithinAt
  exact (carry_line isPreconnected_Ico hv hh ⟨le_rfl,ha⟩ ⟨ht.1.le,ht.2⟩).mp hf

theorem Ready.closes (h : P.Ready) (hk : ∃ᶠ Q in 𝓝 P,Q.Carry f) : P.Carry f := by
  obtain ⟨g,hg⟩ := h.carry
  obtain ⟨Q,hf,hk⟩ := (hk.and_eventually hg.near).exists
  exact hg.prepend (hf.join hk)

theorem edit_trace (P : Base) (u t : ℝ) :
    tr ((P.edit u).F t) (peg 1)=tr (P.F t) (peg 1)+t*(u-P.v) := by
  rw [flow,flow]
  unfold edit d Base.a x Base.u v r SecWeak.A
  ring

theorem edit_end (P : Base) (u : ℝ) : (P.edit u).endTrace=P.endTrace+(u-P.v) := by
  change u+1-P.u-P.x*P.r-P.u+(P.x/2+P.C)*P.d=
    P.v+1-P.u-P.x*P.r-P.u+(P.x/2+P.C)*P.d+(u-P.v)
  ring

theorem end_cont : Continuous endTrace := by
  unfold endTrace Base.a C Base.u d x v r SecWeak.A;fun_prop

theorem Carry.shortcut (h : P.Carry f) (hd : 0<P.d) (ht : 0<t) (hpos : 0<tr (P.F t) (peg 1))
    (hv : P.v≤a) (hend : 0≤(P.edit a).endTrace)
    (hm : ∀ u∈Icc P.v a, (P.edit u).Valid ∧ ∀ b : (P.edit u).Valid,t∉b.path.seen) :
    Face.reaches f := by
  have hc : Continuous P.edit := by unfold edit;fun_prop
  have ha : (P.edit P.v).first<0 := h.ready.negative hd
  have hh (u) (hu : u∈Icc P.v a) (hf : (P.edit u).first<0) : (P.edit u).Ready := by
    obtain ⟨w,hw⟩ := hm u hu
    apply w.early hd hf ht _ (hw w)
    rw [edit_trace]
    exact add_pos_of_pos_of_nonneg hpos (mul_nonneg ht.le (sub_nonneg.mpr hu.1))
  let S := {u | (P.edit u).first<0}
  by_cases he : Icc P.v a⊆S
  · have hf := (carry_line (f:=f) isPreconnected_Icc hc.continuousOn
      (fun u hu => hh _ hu (he hu)) (left_mem_Icc.mpr hv) (right_mem_Icc.mpr hv)).mp h
    exact (show (P.edit a).Good from ⟨(hm _ (right_mem_Icc.mpr hv)).1,hd,hend⟩).cover hf
  obtain ⟨u,hu,hU⟩ := Set.not_subset.mp he
  have hS : IsOpen S := isOpen_lt (cont_first.comp hc) continuous_const
  obtain ⟨b,hb,hb',hsub⟩ := reaches_boundary hu.1 ha hU (fun _ _ h => hS.mem_nhds h)
  have hi : b∈Icc P.v a := ⟨hb.1.le,hb.2.trans hu.2⟩
  have hv := travel hb.1 (fun _ _ => hc.continuousAt)
    (fun u hu => hh _ ⟨hu.1,hu.2.le.trans hi.2⟩ (hsub hu)) (show (P.edit P.v).Carry f from h)
  have hn : ∀ᶠ t in 𝓝[<] b,(P.edit t).first<0 := by
    filter_upwards [Ioo_mem_nhdsLT hb.1] with t ht
    exact hsub ⟨ht.1.le,ht.2⟩
  have he : (P.edit b).first≤0 := le_of_tendsto
    (((cont_first.comp hc).tendsto b).mono_left nhdsWithin_le_nhds) (hn.mono fun _ h => h.le)
  have he : (P.edit b).Edge := ⟨(hm b hi).1,hd,he.antisymm (le_of_not_gt hb')⟩
  exact Face.edge_reaches he (he.limits (((hc.tendsto b).mono_left nhdsWithin_le_nhds).frequently (hn.and hv).frequently))

theorem Valid.corner (w : P.Valid) (ht : 0<t) (he : P.endTrace=0)
    (hblock : ∀ᶠ Q in 𝓝 P, ∀ b : Q.Valid,t∉b.path.seen)
    (harrive : ∃ᶠ Q in 𝓝 P,Q.Carry f ∧ 0<Q.d ∧ 0<tr (Q.F t) (peg 1)) : Face.reaches f := by
  let F := fun x : Base × ℝ => x.1.edit (x.1.v+x.2*|x.1.endTrace|)
  have hc : Continuous F := by unfold F edit v r;have hh:=end_cont;fun_prop
  have hnear : ∀ᶠ Q in 𝓝 P,∀ s∈Icc (0:ℝ) 1,
      (F (Q,s)).Valid ∧ ∀ b : (F (Q,s)).Valid,t∉b.path.seen := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s _
    have hv := hc.tendsto (P,s)
    rw [show F (P,s)=P by simp only [F,he,abs_zero,mul_zero,add_zero,edit_id]] at hv
    exact hv.eventually (w.near.and hblock)
  obtain ⟨Q,⟨hq,hd,hp⟩,hh⟩ := (harrive.and_eventually hnear).exists
  rcases le_or_gt 0 Q.endTrace with hu|hu
  · exact (show Q.Good from ⟨hq.choose,hd,hu⟩).cover hq
  let b := |Q.endTrace|
  have hb : 0<b := abs_pos.mpr hu.ne
  apply hq.shortcut hd ht hp (le_add_of_nonneg_right hb.le) (by rw [edit_end];unfold b;rw [abs_of_neg hu];linarith)
  intro u hu
  let k:=(u-Q.v)/b
  have hk : k∈Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hu.1) hb.le,(div_le_one hb).mpr (by linarith only [hu.2])⟩
  have he : F (Q,k)=Q.edit u := by
    change Q.edit (Q.v+(u-Q.v)/b*b)=_
    rw [div_mul_cancel₀ _ hb.ne'];congr 1;ring
  rw [←he];exact hh k hk

end Chambers.SecPair.Base
