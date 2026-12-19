import LagunaLava261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
theorem Hit.Breath.near {a:Sheet} (h:Hit.Breath (a.F 0)) (hp:a.Plateau):
    ∀ᶠ b in 𝓝 a,Hit.Breath (b.F 0):=by
  obtain ⟨z,hw,hv⟩:=h
  have hc:Continuous (fun b:Sheet=>b.F 0):=Sheet.cout.comp (continuous_id.prodMk continuous_const)
  have hd:ContinuousAt (fun b:Sheet=>Hit.D (b.F 0,z)) a:=
    (Hit.regular (hw.2 z ⟨hw.1,le_rfl⟩) (a.mark _).1).1.continuousAt.comp_of_eq
      (hc.continuousAt.prodMk continuousAt_const) rfl
  filter_upwards [(hc.tendsto _).eventually (hw.near hp),hd.eventually_lt_const hv] with b hb hv
  exact ⟨z,hb (b.mark 0).1,hv⟩
namespace Lagoon.Bar
open Hold.Isle (Drive)
variable {X Y J:Bar} {E:Base}
def fired (X:Bar):=X.proper ∧ Moored (X.splitSh.F 0)
theorem travelF {F:ℝ→Bar} (hc:Continuous F) (hf:(F 0).fire f)
    (h:∀s∈Icc (0:ℝ) 1,(F s).fired):(F 1).fire f:=by
  let M:=fun s=>(F s).splitSh.F 0
  have hl:ContinuousOn M (Icc 0 1):=fun s hs=>
    (Sheet.cont.continuousAt.comp (((h s hs).1.cs.comp hc.continuousAt).prodMk continuousAt_const)).continuousWithinAt
  have hu:=h _ (right_mem_Icc.mpr zero_le_one)
  refine ⟨hu.1,hu.1.side,?_,hu.2⟩
  apply Sct.wall hf.2.2.1 (isPreconnected_Icc.image _ hl) _
    (mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one)) (mem_image_of_mem _ (right_mem_Icc.mpr zero_le_one))
  rintro _ ⟨s,hs,rfl⟩;exact (h s hs).2.localClass
theorem advanceF (hp:Drive X.base (-(fderiv ℝ base X J))) (h:X.Twin) (hf:Hit.Breath (X.splitSh.F 0)) (ho:(field f).cycles.encard=1):
    ∀ᶠ w:Step in 𝓝 (X,J,0),w.1.fire f → 0≤w.2.2 →(w.1+w.2.2 • w.2.1).floe →(w.1+w.2.2 • w.2.1).fired:=by
  have hi:=h.1.1.r.ne'
  have hu:Tendsto (fun w:Step=>w.1+w.2.2 • w.2.1) (𝓝 (X,J,0)) (𝓝 X):=by simpa using Keel.cadd.tendsto (X,J,0)
  have ht:Tendsto (fun w:Step=>((w.1+w.2.2 • w.2.1).base,-slope X w,w.2.2)) (𝓝 (X,J,0)) (𝓝 (X.base,-(fderiv ℝ base X J),0)):=
    ((X.cbase hi).tendsto.comp hu).prodMk_nhds ((slopes hi).neg.prodMk_nhds (continuous_snd.snd.tendsto _))
  filter_upwards [ht.eventually hp,hu.eventually h.1.near,hu.eventually (h.cs.eventually (hf.near h.side))] with w he hy hn hw ht hg
  have hv:(w.1+w.2.2 • w.2.1).proper:=⟨hy,hg⟩
  refine ⟨hv,?_⟩
  rcases ht.eq_or_lt with ht|ht
  · simpa only [←ht,zero_smul,add_zero] using hw.2.2.2
  have hx:=hv.side.breathe hn
  apply hv.side.secure hx
  apply hv.side.unstorm hx
  rw [←hv.field]
  apply he ht (hv.field.symm ▸ hv.side.sectorial)
  change Laguna.Permit ((w.1+w.2.2 • w.2.1).base+w.2.2 • (-slope X w))
  simp only [slope,ite_eq_left ht,smul_neg,smul_smul,mul_inv_cancel₀ ht.ne',one_smul,neg_sub,add_sub_cancel,hw.1.field]
  exact Laguna.permit hw.2 ho
theorem glideF (hp:Drive X.base (-(fderiv ℝ base X J))) (h:X.Twin) (hf:Hit.Breath (X.splitSh.F 0)) (ho:(field f).cycles.encard=1):
    ∀ᶠ w:Step in 𝓝 (X,J,0),w.1.fire f → 0<w.2.2 →(w.1+w.2.2 • w.2.1).floe →(w.1+w.2.2 • w.2.1).fire f:=by
  let P:=fun w:Step×ℝ=>(w.1.1,w.1.2.1,w.2*w.1.2.2)
  have cp:Continuous P:=by unfold P;fun_prop
  have hm:∀ᶠ w:Step in 𝓝 (X,J,0),∀s∈Icc (0:ℝ) 1,w.1.fire f → 0≤s*w.2.2 →
      (w.1+(s*w.2.2) • w.2.1).floe → (w.1+(s*w.2.2) • w.2.1).fired:=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    have ht:P ((X,J,0),t)=(X,J,0):=by simp [P]
    have hu:=cp.tendsto ((X,J,0),t)
    rw [ht] at hu
    exact hu.eventually (advanceF hp h hf ho)
  filter_upwards [hm] with w hw hy ht hg
  let F:=fun s:ℝ=>w.1+(s*w.2.2) • w.2.1
  have hs:∀s∈Icc (0:ℝ) 1,(F s).fired:=by
    intro s hh
    apply hw s hh hy (mul_nonneg hh.1 ht.le)
    convert hy.1.2.lerp hg hh using 1;module
  have hz:F 0=w.1:=by simp [F]
  have hu:F 1=w.1+w.2.2 • w.2.1:=by simp [F]
  have hc:Continuous F:=by unfold F;fun_prop
  rw [←hu]
  exact travelF hc (hz.symm ▸ hy) hs
theorem departF (hp:Drive X.base (-(fderiv ℝ base X J))) (h:X.Twin) (hf:Hit.Breath (X.splitSh.F 0)) (ho:(field f).cycles.encard=1)
    (hw:X.lava f):
    ∀ᶠ w:Bar×ℝ in 𝓝 (J,0),0<w.2 → (X+w.2 • w.1).bank → (X+w.2 • w.1).lava f:=by
  obtain ⟨T,hT,hopen,ht₀⟩:=mem_nhds_iff.mp (glideF hp h hf ho)
  have hc:Continuous (fun w:Bar×ℝ=>(X,w)):=continuous_const.prodMk continuous_id
  filter_upwards [(hc.tendsto (J,0)).eventually (hopen.eventually_mem ht₀)] with w he ht hl
  let F:=fun Z:Bar=>fun Y:Bar=>(Y,w.2⁻¹ • (Z-Y),w.2)
  have hb:Continuous (fun Z=>F Z X):=by unfold F;fun_prop
  have h₀:F (X+w.2 • w.1) X=(X,w):=by simp [F,ht.ne']
  refine (hl.dense.and_eventually ((hb.tendsto _).eventually (hopen.eventually_mem (h₀.symm ▸ he)))).mono ?_
  rintro Z ⟨hg,hh⟩
  have hu:Continuous (F Z):=by unfold F;fun_prop
  obtain ⟨Y,hy,hk⟩:=(hw.and_eventually ((hu.tendsto X).eventually (hopen.eventually_mem hh))).exists
  have ha:=hT hk hy ht
  simp only [F,smul_smul,mul_inv_cancel₀ ht.ne',one_smul,add_sub_cancel] at ha
  exact ha hg
theorem arcF (hp:Drive X.base (-E)) (h:X.Twin) (hf:Hit.Breath (X.splitSh.F 0)) (ho:(field f).cycles.encard=1)
    (hw:X.lava f)
    {L:ℝ→Bar} (hz:L 0=X) (hl:DifferentiableAt ℝ L 0) (he:HasDerivAt (base ∘ L) E 0):
    ∀ᶠ t in 𝓝[>] (0:ℝ),(L t).bank → (L t).lava f:=by
  subst X
  have hd:=hl.hasDerivAt.tendsto_slope_zero_right
  simp only [zero_add] at hd
  have hu:=(((smbase h.1.1.r.ne').differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 hl.hasDerivAt).unique he
  rw [←hu] at hp
  filter_upwards [(hd.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)).eventually (departF hp h hf ho hw),self_mem_nhdsWithin] with t hh ht
  have hi:0<t:=ht
  simpa [hi.ne'] using hh ht
end Lagoon.Bar
end Chambers.Sct.Inlet
