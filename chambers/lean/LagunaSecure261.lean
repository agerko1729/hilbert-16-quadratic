import LagunaDrive261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
open Hold.Isle
theorem Laguna.leanBack {P D:Base} (h:Drive P D) (hp:Cut.Sectorial P)
    {L:ℝ→Base} (h₀:L 0=P) (h₁:HasDerivAt L D 0) (he:∃ᶠ t in 𝓝[>] (0:ℝ),Permit (L t)):Stormless P:=by
  have ht:Tendsto (fun t=>(P,t⁻¹ • (L t-P),t)) (𝓝[>] (0:ℝ)) (𝓝 (P,D,0)):=by
    have hx:=h₁.tendsto_slope_zero_right
    simp only [zero_add,h₀] at hx
    exact tendsto_const_nhds.prodMk_nhds (hx.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds))
  obtain ⟨t,hx,ht',hy⟩:=(he.and_eventually (eventually_mem_nhdsWithin.and (ht.eventually h))).exists
  have hq:0<t:=ht'
  apply hy hq hp
  simpa only [smul_smul,mul_inv_cancel₀ hq.ne',one_smul,add_sub_cancel] using hx
namespace Sheet
open Node.Elliptic (Trap)
open Lagoon (Sec)
variable {a b:Sheet} {c:Sec}
theorem Plateau.calm (h:a.Plateau) (hf:Hit.Breath (a.F 0)):Calm a.helm.model:=
  ⟨h.high,h.wind hf,h.index,h.d,h.screen.apart⟩
theorem Side.unstorm (h:a.Side) (hw:Trap (a.F 0)) (hp:Stormless a.helm.model):¬circuit a.helm.model.W:=by
  intro he
  have hh:=Lagoon.port_pull h.push h.good.frequency.ne' h.live.direct (h.good.split_weak h.split hw) (h.good.range _).sector
  obtain ⟨K,hk,hs⟩:=hh.rim he
  exact hp K hk hs
theorem Side.secure (h:a.Side) (hw:Trap (a.F 0)) (hp:¬circuit a.helm.model.W):Lagoon.Moored (a.F 0):=
  h.moored hw fun he=>hp ((Lagoon.inv_push h.push h.good.frequency.ne').orbital.carry_circuit
    (scale_circuit (inv_pos.mpr h.good.frequency) he))
theorem Coal.safe (h:a.Coal f):¬circuit a.helm.model.W:=fun he=>h.2.2.safe
  (h.1.push.orbital.carry_circuit (scale_circuit h.1.good.frequency he))
theorem Side.held (h:b.Side) (hc:c.Fiber b.helm)
    (hf:∃ᶠ a in 𝓝 b,a.Coal f ∧ c.Fiber a.helm ∧ a.helm.α^2≤b.helm.α^2)
    (ho:(field f).cycles.encard=1):b.Coal f:=by
  let e:=b.helm
  have hp:0<e.P:=h.good.leading
  have hl:e.Live:=h.live
  have ht:Tendsto (fun a:Sheet=>e.time a.helm) (𝓝 b) (𝓝 0):=by
    have h₀:ContinuousAt (fun a:Sheet=>e.time a.helm) b:=(hl.ct e).comp_of_eq chelm.continuousAt rfl
    simpa only [show e.time b.helm=0 from e.time0] using h₀.tendsto
  have hu:∃ᶠ t in 𝓝 (0:ℝ),0≤t ∧ Laguna.Permit (e.arc t) ∧ ¬circuit (e.arc t).W:=by
    apply ht.frequently
    refine hf.mono fun a ha=>⟨hl.later hp ha.2.2,?_⟩
    rw [((hc.reverse.trans ha.2.1).agree hp.ne' (hl.tz hp.ne' a.helm)).1]
    exact ⟨Laguna.permit ha.1 ho,ha.1.safe⟩
  have hh:=hf.mono fun _ h=>h.1
  have hv:=h.good.plateau h.split
  have hz:=hv.breath hh ho
  have hb:=h.breathe hz
  apply h.relates hh
  apply h.secure hb
  rcases Sec.incoming hu with he|he
  · rw [e.arc0 hp.ne'] at he;exact he.2
  have hpass:=hl.pass hp.ne' (h.pressure (h.anchor hb))
  exact h.unstorm hb (Laguna.leanBack ((hv.calm hz).drive hpass) h.sectorial (e.arc0 hp.ne')
    (hl.derivative hp.ne') (he.mono fun _ he=>he.1))
end Sheet
end Chambers.Sct.Inlet
