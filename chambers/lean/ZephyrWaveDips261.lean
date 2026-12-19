import ZephyrWaveQuiet261
import ZephyrSpire261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open FourCycles (Params)
variable {m:Plane} {p:Params} {f:Coeff} {x:ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
namespace Zephyr
namespace Tidepool
open Arch.Arc.Loom (Scene)
namespace Quiet
private abbrev Motion:=((Shelf.Site×ℝ)×ℝ)×Shelf.Site
theorem dips (h:Quiet p m x) (a:Scene p m) (d:Shelf.Site) (hd:fderiv ℝ a.gap (codeP p,x) (d,0)<0):
    ∀ᶠz:((Shelf.Site×ℝ)×ℝ)×Shelf.Site in 𝓝 (((codeP p,x),0),d),
      0<z.1.2 → (∃m,Stone f (param z.1.1.1) m z.1.1.2) →
      Touch 1 true f (z.1.1.1+z.1.2 • z.2) → Rig 1 true (param (z.1.1.1+z.1.2 • z.2)):=by
  let O:Motion:=(((codeP p,x),0),d)
  let shift:Motion→Shelf.Site:=fun z=>z.1.1.1+z.1.2 • z.2
  have hv:Tendsto shift (𝓝 O) (𝓝 (codeP p)):=by
    have hh:ContinuousAt shift O:=by unfold shift;fun_prop
    simpa only [shift,O,zero_smul,add_zero] using hh.tendsto
  have hu:Tendsto (fun z:Motion=>z.1.1.1) (𝓝 O) (𝓝 (codeP p)):=continuousAt_fst.fst.fst
  have hr:AnalyticAt ℝ a.gap (codeP p,x):=(a.reg h.toSun h.hit.ray h.hit.zero).1
  have hm:=no_neutral_iterated hr h.hit.ray.pos hd (by simpa only [a.here] using h.order)
  have hw:Tendsto (fun z:Motion×ℝ=>(z.1.1.1.1,z.1.1.1.2,z.1.2,z.1.1.2,z.2))
      (𝓝 (O,x)) (𝓝 (codeP p,x,d,0,x)):=by
    apply ContinuousAt.tendsto;fun_prop
  obtain ⟨U,hU,V,hV,h₀⟩:=mem_nhds_prod_iff.mp (hw.eventually hm)
  filter_upwards [hU,hu.eventually (h.visible a),hv.eventually (h.visible a),
    hv.eventually (h.near_root a hV)] with z hz ⟨hu,_,_⟩ ⟨hv,hT,hcold⟩ hN ht ⟨m,hs⟩ hC
  have he:=hu.toSun.upper_eq hu.pure hu.upper hu.zero hs.hit.pos hs.hit.zero
  subst m
  have hj:Hard (param (shift z)) (a.mark (shift z)):=by
    intro y hy hh
    exact h₀ (show (z,y)∈U×ˢ V from ⟨hz,hN y hy hh⟩) ht (sub_eq_zero.mpr hs.hit.fix) hs.flat
      (fun _ hr=>hs.below _ hr.1 hr.2) ⟨sub_eq_zero.mpr hy.fix,hh⟩
  have hw:=hv.toGood.regular hv.upper hv.zero hcold.ne hv.safe hj hT.lower
  exact Good.known hv.toGood hv.upper hv.zero hC.rig hw hcold
end Quiet
end Tidepool
end Zephyr
end Chambers.Ascend.Dune