import LagunaFloat261

/-! Inward passage through the closure of a clean region. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Bar
variable {X Y J:Bar} {E:Base}
def whiteIce (X:Bar):=X.proper ∧ X.splitSh.Ice
theorem bank.dense (h:X.bank):∃ᶠ Y in 𝓝 X,Y.floe:=by
  let L:=fun t:ℝ=>((X.r,X.z),(X.m-t,X.n-2*t))
  have hl:Continuous L:=by unfold L;fun_prop
  have he:L 0=X:=by simp [L,r,z,m,n]
  have hh:∀ᶠ t in 𝓝[>] (0:ℝ),floe (L t):=by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hp:0<t:=ht
    change X.n-2*t<X.m-t ∧ X.m-t<0
    constructor <;> linarith only [h.1,h.2,hp]
  exact ((he ▸ hl.tendsto 0).mono_left nhdsWithin_le_nhds).frequently hh.frequently
theorem floe.lerp (h:X.floe) (k:Y.floe) (ht:t∈Icc (0:ℝ) 1):((1-t) • X + t • Y).floe:=by
  have key:∀a b:ℝ,0<a → 0<b → 0<(1-t)*a+t*b:=by
    intro a b ha hb
    rcases ht.1.eq_or_lt with he|hp
    · rwa [←he,zero_mul,sub_zero,one_mul,add_zero]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) ha.le) (mul_pos hp hb)
  change (1-t)*X.n+t*Y.n<(1-t)*X.m+t*Y.m ∧ (1-t)*X.m+t*Y.m<0
  exact ⟨by linarith only [key _ _ (sub_pos.mpr h.1) (sub_pos.mpr k.1)],by linarith only [key _ _ (neg_pos.mpr h.2) (neg_pos.mpr k.2)]⟩
theorem travelB {F:ℝ→Bar} (hc:Continuous F) (hf:(F 0).splitSh.aimed f)
    (h:∀s∈Icc (0:ℝ) 1,(F s).whiteIce):(F 1).splitSh.aimed f:=by
  let M:=fun s=>(F s).splitSh.F 0
  have hl:ContinuousOn M (Icc 0 1):=fun s hs=>
    (Sheet.cont.continuousAt.comp (((h s hs).1.cs.comp hc.continuousAt).prodMk continuousAt_const)).continuousWithinAt
  apply Hopf.approaches.wall hf (isPreconnected_Icc.image _ hl) _
    (mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one)) (mem_image_of_mem _ (right_mem_Icc.mpr zero_le_one))
  rintro _ ⟨s,hs,rfl⟩
  exact ⟨((F s).splitSh.mark _).1,((F s).splitSh.mark _).2.1,(h s hs).2.ready⟩
theorem advanceB (hp:Pressure X.base (-(fderiv ℝ base X J))) (h:X.white) (hf:X.base.first<0):
    ∀ᶠ w:Step in 𝓝 (X,J,0),w.1.bright f → 0≤w.2.2 →(w.1+w.2.2 • w.2.1).floe →(w.1+w.2.2 • w.2.1).whiteIce:=by
  have hi:=h.1.r.ne'
  have hu:Tendsto (fun w:Step=>w.1+w.2.2 • w.2.1) (𝓝 (X,J,0)) (𝓝 X):=by simpa using Keel.cadd.tendsto (X,J,0)
  have ht:Tendsto (fun w:Step=>((w.1+w.2.2 • w.2.1).base,-slope X w,w.2.2)) (𝓝 (X,J,0)) (𝓝 (X.base,-(fderiv ℝ base X J),0)):=
    ((X.cbase hi).tendsto.comp hu).prodMk_nhds ((slopes hi).neg.prodMk_nhds (continuous_snd.snd.tendsto _))
  filter_upwards [ht.eventually hp,hu.eventually h.near,hu.eventually ((X.first_cont hi).eventually_lt_const hf)] with w he hy hn hw ht hg
  have hv:(w.1+w.2.2 • w.2.1).proper:=⟨hy,hg⟩
  refine ⟨hv,?_⟩
  rcases ht.eq_or_lt with ht|ht
  · simpa only [←ht,zero_smul,add_zero] using hw.2.1
  have hz:∀K,¬Guard (w.1+w.2.2 • w.2.1).base.W K:=by
    intro K hK
    have hh:=he ht (hv.field.symm ▸ hv.side.sectorial) ⟨K,hK⟩
    change Hold.crossing ((w.1+w.2.2 • w.2.1).base+w.2.2 • (-slope X w)) at hh
    simp only [slope,ite_eq_left ht,smul_neg,smul_smul,mul_inv_cancel₀ ht.ne',one_smul,neg_sub,add_sub_cancel] at hh
    exact hh.2 (hw.1.free.mp hw.2.1)
  rw [hv.field] at hn hz
  have hs:=hv.side.sign.mp hn
  exact ⟨hv.side,hs,(hv.side.free hs).mp ⟨(hv.side.harbor hs).clean (SecWeak.origin ..).2.1 hz,hn⟩⟩
theorem glideB (hp:Pressure X.base (-(fderiv ℝ base X J))) (h:X.white) (hf:X.base.first<0):
    ∀ᶠ w:Step in 𝓝 (X,J,0),w.1.bright f → 0<w.2.2 →(w.1+w.2.2 • w.2.1).floe →(w.1+w.2.2 • w.2.1).bright f:=by
  let P:=fun w:Step×ℝ=>(w.1.1,w.1.2.1,w.2*w.1.2.2)
  have cp:Continuous P:=by unfold P;fun_prop
  have hm:∀ᶠ w:Step in 𝓝 (X,J,0),∀s∈Icc (0:ℝ) 1,w.1.bright f → 0≤s*w.2.2 →
      (w.1+(s*w.2.2) • w.2.1).floe → (w.1+(s*w.2.2) • w.2.1).whiteIce:=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    have ht:P ((X,J,0),t)=(X,J,0):=by simp [P]
    have hu:=cp.tendsto ((X,J,0),t)
    rw [ht] at hu
    exact hu.eventually (advanceB hp h hf (f:=f))
  filter_upwards [hm] with w hw hy ht hg
  let F:=fun s:ℝ=>w.1+(s*w.2.2) • w.2.1
  have hs:∀s∈Icc (0:ℝ) 1,(F s).whiteIce:=by
    intro s hh
    apply hw s hh hy (mul_nonneg hh.1 ht.le)
    convert hy.1.2.lerp hg hh using 1;module
  have hz:F 0=w.1:=by simp [F]
  have hu:F 1=w.1+w.2.2 • w.2.1:=by simp [F]
  have hc:Continuous F:=by unfold F;fun_prop
  rw [←hu]
  obtain ⟨hr,ha⟩:=hs _ (right_mem_Icc.mpr zero_le_one)
  exact ⟨hr,ha,travelB hc (hz.symm ▸ hy.2.2) hs⟩
theorem departB (hp:Pressure X.base (-(fderiv ℝ base X J))) (h:X.white) (hf:X.base.first<0)
    (hw:X.spark f):
    ∀ᶠ w:Bar×ℝ in 𝓝 (J,0),0<w.2 → (X+w.2 • w.1).bank → (X+w.2 • w.1).spark f:=by
  obtain ⟨T,hT,hopen,ht₀⟩:=mem_nhds_iff.mp (glideB hp h hf (f:=f))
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
theorem arcB (hp:Pressure X.base (-E)) (h:X.white) (hf:X.base.first<0)
    (hw:X.spark f)
    {L:ℝ→Bar} (hz:L 0=X) (hl:DifferentiableAt ℝ L 0) (he:HasDerivAt (base ∘ L) E 0):
    ∀ᶠ t in 𝓝[>] (0:ℝ),(L t).bank → (L t).spark f:=by
  subst X
  have hd:=hl.hasDerivAt.tendsto_slope_zero_right
  simp only [zero_add] at hd
  have hu:=(((smbase h.1.r.ne').differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 hl.hasDerivAt).unique he
  rw [←hu] at hp
  filter_upwards [(hd.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)).eventually (departB hp h hf (f:=f) hw),self_mem_nhdsWithin] with t hh ht
  have hi:0<t:=ht
  simpa [hi.ne'] using hh ht
end Lagoon.Bar
end Chambers.Sct.Inlet
