import LagunaSlalom261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Bar
variable {X Y J:Bar} {E:Base}
theorem departIce (hp:Pressure X.base (-(fderiv ℝ base X J))) (h:X.white) (hf:X.base.first<0)
    (hw:X.spark f):
    ∀ᶠ w:Bar×ℝ in 𝓝 (J,0),0<w.2 → ∀ᶠ Y in 𝓝 (X+w.2 • w.1),Y.floe → Y.bright f:=by
  obtain ⟨T,hT,hopen,ht₀⟩:=mem_nhds_iff.mp (glideB hp h hf (f:=f))
  have hc:Continuous (fun w:Bar×ℝ=>(X,w)):=continuous_const.prodMk continuous_id
  filter_upwards [(hc.tendsto (J,0)).eventually (hopen.eventually_mem ht₀)] with w he ht
  let F:=fun Z:Bar=>fun Y:Bar=>(Y,w.2⁻¹ • (Z-Y),w.2)
  have hb:Continuous (fun Z=>F Z X):=by unfold F;fun_prop
  have h₀:F (X+w.2 • w.1) X=(X,w):=by simp [F,ht.ne']
  filter_upwards [(hb.tendsto _).eventually (hopen.eventually_mem (h₀.symm ▸ he))] with Z hh hg
  have hu:Continuous (F Z):=by unfold F;fun_prop
  obtain ⟨Y,hy,hk⟩:=(hw.and_eventually ((hu.tendsto X).eventually (hopen.eventually_mem hh))).exists
  have ha:=hT hk hy ht
  simp only [F,smul_smul,mul_inv_cancel₀ ht.ne',one_smul,add_sub_cancel] at ha
  exact ha hg
theorem arcIce (hp:Pressure X.base (-E)) (h:X.white) (hf:X.base.first<0)
    (hw:X.spark f)
    {L:ℝ→Bar} (hz:L 0=X) (hl:DifferentiableAt ℝ L 0) (he:HasDerivAt (base ∘ L) E 0):
    ∀ᶠ t in 𝓝[>] (0:ℝ),∀ᶠ Y in 𝓝 (L t),Y.floe → Y.bright f:=by
  subst X
  have hd:=hl.hasDerivAt.tendsto_slope_zero_right
  simp only [zero_add] at hd
  have hu:=(((smbase h.1.r.ne').differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 hl.hasDerivAt).unique he
  rw [←hu] at hp
  filter_upwards [(hd.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)).eventually (departIce hp h hf (f:=f) hw),self_mem_nhdsWithin] with t hh ht
  have hi:0<t:=ht
  simpa [hi.ne'] using hh ht
end Lagoon.Bar
end Chambers.Sct.Inlet
