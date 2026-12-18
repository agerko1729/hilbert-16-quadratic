import SctJetPast261

/-! The first failure along a regular weak
    path would supply a later guard. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Cut
open Wheel
variable {P E : Base} {V : Plane→Plane} {f : Coeff}

theorem open_fieldGap : IsOpen {P | FieldGap P} := by
  have h₁ : Continuous Base.a := by unfold Base.a;fun_prop
  have h₂ : Continuous (fun P : Base=>(-P.h)^2) := by unfold Base.h;fun_prop
  have h₃ : Continuous (fun P : Base=>4*P.a*P.b) := by unfold Base.a Base.b;fun_prop
  exact (isOpen_lt continuous_const h₁).inter (isOpen_lt h₂ h₃)

theorem open_holds : IsOpen {P | Holds P} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro P ⟨hg,h,hv⟩
  obtain ⟨δ,hd,hs⟩:=cool_rim hv
  have ht := (Base.contW.tendsto P).prodMk_nhds (tendsto_const_nhds (x:=(0:Plane)))
  have hh := (good_infinity_persists h.infinite).and (Limit.simple_no_circuit h.simple h.infinite h.nocircuit)
  filter_upwards [ht.eventually (h.capture hd),(Base.contW.tendsto P).eventually hh,hs,
    open_fieldGap.eventually_mem hg,Base.cont_first.continuousAt.eventually_lt_const hv] with Q hx he hs hg hv
  change SecWeak.Gap Q.a Q.b (-Q.h) at hg
  have hs₀ : Node.Elliptic.Sole Q.W:=hg.sole _
  refine ⟨hg,⟨hs₀.1,hs₀.2.1,(SecWeak.origin ..).2.1,hs₀.simple,he.1,he.2,?_,?_⟩,hv⟩
  · intro z T hz
    have hK:=hz.projects
    have h₁:=periodic_guard (g:=Q.W) (SecWeak.rotor ..) hs₀.2.1 hK (hs₀.surrounds _ hK)
    obtain ⟨r,_,hp⟩:=h₁.point (p:=(1,0)) (by simp)
    have h₂:= (hx _ hK).2 hp.1
    change dist _ (0:Plane)<δ at h₂
    rw [dist_zero_right] at h₂
    exact (hs hg _ h₁ _ hp).not_ge h₂.le
  intro q hq hd _
  by_contra hn;exact (hs₀.2.2 _ hq hn).not_gt hd

def admiss (P : Base) := (cutLift P).Valid ∧ P.first<0 ∧ 0<P.d

theorem admiss.pure (h : admiss P) (he : Holds P) : (cutLift P).Pure := ⟨h.1,he.2⟩
theorem holds_of_pure (h : (cutLift P).Pure) : Holds P := ⟨h.1.gap,h.2⟩

theorem propagate {s t : ℝ} {L : ℝ→Base} (_ht : s≤t)
    (hc : ContinuousOn L (Icc s t)) (ha : ∀ x∈Icc s t,admiss (L x))
    (he : ∀ x∈Ioc s t,∃ E V,HasDerivAt (fun r=>L (x-r)) E 0 ∧ works (L x) E V)
    (hs : Holds (L s)) : ∀ x∈Icc s t,Holds (L x) := by
  by_contra! hn
  obtain ⟨x,hx,hn⟩:=hn
  let T:=Icc s t∩L ⁻¹' {P|Holds P}ᶜ
  have hT : IsCompact T := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc open_holds.isClosed_compl) inter_subset_left
  obtain ⟨u,⟨hu,he'⟩,hm⟩:=hT.exists_isLeast ⟨x,hx,hn⟩
  have hh : s<u := hu.1.lt_of_ne (fun e=>he' (e ▸ hs))
  obtain ⟨E,V,hd,hV⟩:=he _ ⟨hh,hu.2⟩
  have hp:=ha u hu
  have hv : ∀ᶠ t in 𝓝[>] (0:ℝ), Holds (L (u-t)) := by
    filter_upwards [show ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 (u-s) from Ioo_mem_nhdsGT (sub_pos.mpr hh)] with r hr
    by_contra! hn
    have hx : u-r∈T:=⟨⟨by linarith only [hr.2],(sub_le_self _ hr.1.le).trans hu.2⟩,hn⟩
    exact (sub_lt_self u hr.1).not_ge (hm hx)
  have hno:=hV.past hp.1.gap hp.2.2 (by simp) hd hv.frequently
  exact he' ⟨hp.1.gap,hp.1.loose.clean hno,hp.2.1⟩

theorem reaches {s t : ℝ} {L : ℝ→Base} (ht : s≤t)
    (hc : ContinuousOn L (Icc s t)) (ha : ∀ x∈Icc s t,admiss (L x))
    (he : ∀ x∈Ioc s t,∃ E V,HasDerivAt (fun r=>L (x-r)) E 0 ∧ works (L x) E V)
    (hs : (cutLift (L s)).Pure) (hf : (cutLift (L s)).Chosen f) :
    (cutLift (L t)).Pure ∧ (cutLift (L t)).Chosen f := by
  have hv:=propagate ht hc ha he (holds_of_pure hs)
  have hy (u) (hu : u∈Icc s t) := (ha _ hu).pure (hv _ hu)
  exact ⟨hy _ (right_mem_Icc.mpr ht),along isPreconnected_Icc hc hy (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) hf⟩
end Chambers.Sct.Cut