import LagunaRally261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
open Lagoon (Moored)
open Node.Elliptic (Related Trap)
variable {a:Sheet}
def Coal (a:Sheet) (f:Coeff):=a.Side ∧ Related f (a.F 0) ∧ Moored (a.F 0)
theorem Side.moored (h:a.Side) (ht:Trap (a.F 0)) (hc:¬circuit (a.F 0)):Moored (a.F 0):=by
  have hp:=h.good.split_weak h.split ht
  have he:0≤tr (a.F 0) 0:=(a.mark 0).2.1.ge
  exact ⟨⟨hp,he,hp.access he (h.good.range 0).sector⟩,hc,ht⟩
theorem Coal.near (h:a.Coal f):∀ᶠ b in 𝓝 a,b.Coal f:=by
  have hc:Continuous (fun b:Sheet=>b.F 0):=cout.comp (continuous_id.prodMk continuous_const)
  have hp:=h.2.2
  filter_upwards [h.1.near,(hc.tendsto _).eventually h.2.1.near,
    (hc.tendsto _).eventually (hp.trap.near hp.rotor),
    (hc.tendsto _).eventually (Limit.simple_no_circuit hp.simple hp.inf hp.safe)] with b hb hr ht hh
  exact ⟨hb,hr,hb.moored (ht (b.mark 0).1) hh⟩
theorem Side.relates (h:a.Side) (hf:∃ᶠ b in 𝓝 a,b.Coal f) (hp:Moored (a.F 0)):a.Coal f:=by
  have hc:Continuous (fun b:Sheet=>b.F 0):=cout.comp (continuous_id.prodMk continuous_const)
  obtain ⟨g,hg⟩:=hp.localClass.2
  obtain ⟨b,hb,hk⟩:=(hf.and_eventually ((hc.tendsto _).eventually hg.near)).exists
  have hj:=hb.2.1.unique hk hb.2.2.localClass.1
  exact ⟨h,hg.mono (fun _ h h' he=>hj.trans (h h' he)),hp⟩
theorem Coal.cold (h:a.Coal f) (ho:(field f).cycles.encard=1) (hs:a.sign≤0):Flue f:=by
  have hc:Continuous a.changeQ:=by unfold changeQ;fun_prop
  have ht:Tendsto a.changeQ (𝓝[<] a.q) (𝓝 a):=(hc.tendsto _).mono_left nhdsWithin_le_nhds
  obtain ⟨x,hx,hh⟩:=((show ∀ᶠ x in 𝓝[<] a.q,x∈Ioo 0 a.q from Ioo_mem_nhdsLT h.1.good.1.1).and (ht.eventually h.near)).exists
  have hs:=h.1.stair.lower h.1.good hs hx.1.le hx.2
  have hd:(a.changeQ x).Ice:=⟨hh.1,hs,hh.2.2.clean hh.2.1 ho ((a.changeQ x).mark 0).2.1 (hh.1.good.attracts hs)⟩
  exact ⟨_,hd,hh.2.1.approaches hd.ready⟩
end Sheet
end Chambers.Sct.Inlet
