import SkiesJetSlope261

/-! Local persistence under a straight finite-sector parameter
motion. The estimates work uniformly at nearby starting points. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Jet.Patch
open Chambers.Affine Wheel
variable {p C:ℝ} {x:Patch}
theorem Terrain.good (hx:Terrain p x) (hc:0<C):Sheet (model p x C) ∧ ell (model p x C)<0:=by
  let P:=hx.toBase.table
  have hr:=P.pos hc
  have hj:0<J (P.model C):=(P.opened hc).mp hx.opens
  have ht:0<test (P.model C):=by
    apply (gapJ hr).mpr
    unfold J at hj;linarith only [hj,one_div_pos.mpr (posU hr)]
  have he:ell (P.model C)<0:=by
    rw [coeff hr,P.idL hx.toBase.aligned hc]
    exact mul_neg_of_pos_of_neg (mul_pos hc (span_pos hr)) hx.merit
  exact ⟨⟨hr,P.weak hc,ht⟩,he⟩
theorem Terrain.guard (hx:Terrain p x) (hc:0<C) (hd:¬Dry (model p x C)):
    ∃K,Guard (sec p x).W K:=by
  have he:=hx.good hc
  have hh:∃K,Guard (core (model p x C)) K:=by
    by_contra! hn;exact hd ⟨he.1,he.2,hn⟩
  obtain ⟨K,hK⟩:=hh
  exact (hx.toBase.table.cast hx.toBase.aligned hc).guard (SecWeak.rotor ..) hK
theorem Terrain.capture (hx:Terrain p x):
    ∀ᶠ w:Sct.Base×Sct.Base×ℝ in 𝓝 (sec p x,hx.pull,0),
      0<w.2.2 → Sct.Cut.Sectorial w.1 → (∃K,Guard w.1.W K) → Sct.Hold.crossing (w.1+w.2.2 • w.2.1):=
  hx.settled.capture hx.toBase.wobbles hx.air
theorem Terrain.signal (hx:Terrain p x) (hc:0<C) (hs:Sct.Cut.shelter (sec p x)):Signal (model p x C):=by
  rw [show sec p x=hx.toBase.table.sec from rfl] at hs
  rw [show model p x C=hx.toBase.table.model C from rfl]
  exact Table.signal (P:=hx.toBase.table) hx.toBase.aligned hc hs
theorem Terrain.reverse (hx:Terrain p x) (hc:0<C):
    ∀ᶠ z:Patch×ℝ in 𝓝 (x,0),0<z.2 → ¬Dry (model p z.1 C) →
    Signal (model p (line z.1 hx.back z.2) C):=by
  let F:=fun z:Patch×ℝ=>(sec p z.1,slope (sec p) x hx.back z,z.2)
  let g:=fun z:Patch×ℝ=>line z.1 hx.back z.2
  have ha:=hx.toBase.smooth.1
  have hd:Tendsto F (𝓝 (x,0)) (𝓝 (sec p x,hx.pull,0)):=
    (ha.continuousAt.tendsto.comp (continuous_fst.tendsto _)).prodMk_nhds
      ((slopes hx.back ha).prodMk_nhds (continuous_snd.tendsto _))
  have hu:Tendsto g (𝓝 (x,0)) (𝓝 x):=by
    have he:Continuous g:=by unfold g line;fun_prop
    simpa [g] using he.tendsto (x,0)
  have hh:=hx.capture
  filter_upwards [hd.eventually hh,hu.eventually hx.near,(continuous_fst.tendsto (x,(0:ℝ))).eventually hx.near]
    with z hz hr hj ht hk
  have hi:sec p z.1+z.2 • slope (sec p) x hx.back z=sec p (g z):=by
    unfold slope g;rw [ite_eq_left ht,smul_smul,mul_inv_cancel₀ ht.ne',one_smul];abel
  dsimp only [F] at hz
  have hv:=(hz ht hj.sector (hj.guard hc hk)).1
  change Sct.Cut.shelter (sec p z.1+z.2 • slope (sec p) x hx.back z) at hv
  rw [hi] at hv
  exact hr.signal hc hv
theorem Terrain.forward (hx:Terrain p x) (hc:0<C):
    ∀ᶠ z:Patch×ℝ in 𝓝 (x,0),0<z.2 → Dry (model p z.1 C) →
      Dry (model p (line z.1 hx.toBase.table.drive z.2) C):=by
  let g:=fun z:Patch×ℝ=>(line z.1 hx.toBase.table.drive z.2,z.2)
  have hu:Tendsto g (𝓝 (x,0)) (𝓝 (x,0)):=by
    have he:Continuous g:=by unfold g line;fun_prop
    simpa [g] using he.tendsto (x,0)
  filter_upwards [hu.eventually (hx.reverse hc)] with z hz ht hd
  by_contra hn
  have he:=hz ht hn
  have hi:line (g z).1 hx.back (g z).2=z.1:=by
    unfold line g back line;dsimp only;rw [neg_one_smul,smul_neg];abel
  rw [hi] at he;exact he.not_dry hd
end Chambers.Skies.Median.Jet.Patch