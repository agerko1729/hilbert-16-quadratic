import HingePierTop261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Affine
open Ore.Gust (Vec raw power)
namespace Pier
variable {f g:Coeff} {m z w u v:Plane} {M N:Matrix2} {p q:Vec} {s t:ℝ}
open FourCycles (Params)
open Ascend.Basin (Mark Area)
open Bautin (model)
open Ascend (vertex omega)
variable {b:Params}

open Ascend (Base fit)
theorem companion (hz:Hot f z):∃a:Coeff→Plane,Tendsto a (𝓝 f) (𝓝 z) ∧ ∀ᶠg in 𝓝 f,Hot g (a g):=by
  obtain ⟨a,ha⟩:=Zeros.branch_exists hz.1 hz.2.1.ne
  have hv:Tendsto (fun g:Coeff=>(g,a g)) (𝓝 f) (𝓝 (f,z)):=by
    rw [←ha.start];exact continuousAt_id.prodMk ha.continuous
  refine ⟨a,hv.snd_nhds,?_⟩
  filter_upwards [ha.solves,hv.eventually (Zeros.det_continuous.continuousAt.eventually_lt_const hz.2.1),
    hv.eventually (Zeros.tr_continuous.continuousAt.eventually_const_lt hz.2.2.1),hv.eventually hz.2.2.2.near] with g ha hb hc hd
  exact ⟨ha,hb,hc,hd⟩
theorem Lost.near (h:Lost f m z):∀ᶠu:Input in 𝓝 (f,m,z), Post u.1 u.2.1 u.2.2→Bell u.1→Lost u.1 u.2.1 u.2.2:=by
  have hp:=h.1.cont
  have he:=Ore.bad_limit h.1.city h.2
  filter_upwards [hp.eventually (Ore.stamp h.1.city h.2),
    hp.eventually (Ore.power_reg.continuousAt.eventually_const_lt he)] with u ha hb hu hc
  exact ⟨hu,ha (rings hu.city hb (hu.view.rings.mp hc))⟩
def Go (b:Params):Prop:=Mark b ∧ ∃z,Lost (model b) (vertex b) z
theorem warm_post (h:Mark b) (hq:b.q<0) (ha:Hot (model b) z):Post (model b) (vertex b) z:=
  ⟨⟨Corners.ChamberTag (g:=model b) hq (h.toArea.negative_C hq) rfl rfl rfl,(field_eval ..).symm.trans h.zero,
    (field_det ..).symm.trans_gt h.positive⟩,(field_trace ..).symm.trans h.weak,turning h,ha⟩
theorem Go.any (h:Go b) (hq:b.q<0) (hv:Hot (model b) z):Lost (model b) (vertex b) z:=by
  obtain ⟨hb,w,hw⟩:=h
  have he:=(warm_post hb hq hv).tip hb
  rw [(hw.1.tip hb).only hb.toArea (hb.toArea.negative_C hq) he.2.1 he.1]
  exact hw
theorem mark_cont (b:Params):Continuous (fun v:Base=>vertex (fit b v)):=by
  change Continuous (fun v:Base=>(-b.t,v.1));fun_prop
theorem Go.near (h:Go b) (hq:b.q<0):∀ᶠv in 𝓝 (Ascend.base b),Mark (fit b v)→Bell (model (fit b v))→Go (fit b v):=by
  obtain ⟨_,z,hz⟩:=h
  obtain ⟨a,ha,hp⟩:=companion hz.1.hot
  have ht:=(Ascend.fit_cont b).tendsto (Ascend.base b)
  have hm:=(mark_cont b).tendsto (Ascend.base b)
  have hh:=ht.prodMk_nhds (hm.prodMk_nhds (ha.comp ht))
  filter_upwards [hh.eventually hz.near,ht.eventually hp] with v hv hu hb hg
  exact ⟨hb,_,hv (warm_post hb hq hu) hg⟩

end Pier

end Chambers.Hinge
