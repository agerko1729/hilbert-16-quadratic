import SkiesWaveReverse261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave
open Chambers.Affine Trine Wheel
open Jet.Patch (line line_zero)
variable {p C D R ρ s z u:ℝ} {x:Box} {q:Plane} {G K:Set Plane} {f j:Coeff} {w:Data}
theorem nest_prod {A B:Type*} [TopologicalSpace A] [TopologicalSpace B]
    {P:A×B→Prop} {a:A} {b:B} (h:∀ᶠ u in 𝓝 (a,b),P u):∀ᶠ x in 𝓝 a,∀ᶠ y in 𝓝 b,P (x,y):=by
  obtain ⟨V,hV,W,hW,hh⟩:=mem_nhds_prod_iff.mp h
  exact Filter.Eventually.mono hV (fun _ hv=>Filter.Eventually.mono hW (fun _ hw=>hh ⟨hv,hw⟩))
theorem move_near (x v:Box):Tendsto (fun u:Box×ℝ=>line u.1 v u.2) (𝓝 (x,0)) (𝓝 x):=by
  have h:Continuous (fun u:Box×ℝ=>line u.1 v u.2):=by unfold line;fun_prop
  simpa only [line_zero] using h.tendsto (x,0)
theorem displace (hc:0<C) (hx:Range p x) {S:Set Plane} (hS:S∈𝓝 (mark C)):
    ∀ᶠu:Box×ℝ in 𝓝 (x,0),u.2<0→Clear p C (line u.1 (drive p x) u.2)→L p (line u.1 (drive p x) u.2)<0→
      ∀ᶠs in 𝓝 (0:ℝ),∀G,Orb p C u.1 s G→G⊆S:=by
  obtain ⟨D,R,ρ,hD,hb,hρ,hv⟩:=canvas hc hx hS
  obtain ⟨d,hd,hd'⟩:=exists_between hb
  have hrag:∀q∈mask d R ρ, -1≤q.1 ∧ q.1<b x ∧ q≠0:=fun _ h=>ragged hρ hd' h
  obtain ⟨e,he,hh⟩:=sweep hx (mask_c d R ρ) hrag
  have hf:Tendsto Prod.fst (𝓝 (x,(0:ℝ))) (𝓝 x):=continuousAt_fst.tendsto
  have hs:Tendsto Prod.snd (𝓝 (x,(0:ℝ))) (𝓝 0):=continuousAt_snd.tendsto
  have hg:=move_near x (drive p x)
  have hk:Continuous b:=by unfold b;fun_prop
  filter_upwards [hf.eventually (near_base hx.toBase),hg.eventually (near_base hx.toBase),
    hg.eventually (hk.continuousAt.eventually_const_lt hd'),hs.eventually (bind hx.toBase hd' hd hρ e R),
    hh,hf.eventually (nest_prod hv)] with w h₁ h₂ h₃ h₄ h₅ h₆ hl ha ht
  let y:=line w.1 (drive p x) w.2
  have hu:=detune hx.toBase (mask_c d R ρ) (fun q hq=>⟨(hrag q hq).1,(hrag q hq).2.1⟩) (h₅ hl)
  filter_upwards [h₆,nest_prod hu] with s h₆ h₇ G hG
  by_contra hn
  obtain ⟨K,hK⟩:=h₆ G hG hn
  obtain ⟨v,hv,hv'⟩:=((no_detune hc h₂ ht ha).and (h₇.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨H⟩:=project hc h₄ hd hD.le h₁ h₂ h₃.le hK hv'
  obtain ⟨G,hG⟩:=Screen.lifts (w:=F p C y v) H (h₂.ready hc v) hv.1 hv.2.1
  exact hv.2.2 G hG
end Chambers.Skies.Median.Coast.Wave