import ReefClean261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Reef
open Offset (Raw)
variable {q B C d τ:ℝ}
open FourCycles.Confinement (Signed ZeroTrace HasRay LyapOrder)
variable {z:Space} {w:Site} {i:Kind}
theorem Domain.within (hz:z∈Domain i) (hs:0<(V z-Q z)*W z):Domain i∈𝓝 z:=by
  have hq:ContinuousAt Q z:=continuous_fst.fst.continuousAt
  have hv:ContinuousAt V z:=continuous_fst.snd.continuousAt
  have hw:ContinuousAt W z:=continuous_snd.continuousAt
  have hd:ContinuousAt (fun z=>W z+1+Q z-2*V z) z:=by fun_prop
  have ht:∀ᶠ y in 𝓝 z,y∈i.band:=by
    have hk:=hz.2.2.2
    cases i with
    | low =>
      have hp:ContinuousAt (fun z=>5*V z-T z) z:=by unfold T;fun_prop
      filter_upwards [hp.eventually_const_lt (sub_pos.mpr hk.1),hw.eventually_const_lt hk.2] with y a b
      exact ⟨sub_pos.mp a,b⟩
    | left =>
      have hp:V z<Q z:=sub_neg.mp (neg_of_mul_pos_left hs hk.2.le)
      filter_upwards [hv.eventually_lt hq hp,hw.eventually_lt_const hk.2] with y a b
      exact ⟨a.le,b⟩
    | right =>
      have hp:Q z<V z:=sub_pos.mp (pos_of_mul_pos_left hs hk.2.2.le)
      filter_upwards [hq.eventually_lt hv hp,hv.eventually_lt_const hk.2.1,hw.eventually_const_lt hk.2.2] with y a b c
      exact ⟨a.le,b,c⟩
  filter_upwards [hq.eventually_const_lt hz.1,hq.eventually_lt_const hz.2.1,hd.eventually_const_lt hz.2.2.1,ht] with y a b c h
  exact ⟨a,b,c,h⟩
namespace Base
variable {x:Site}
theorem Clean.cell (hc:Clean x) (hi:(pack x).1∈Domain i):∃ε>0,∀ᶠ y in 𝓝 x,
    0<t y*i.s → run y∈U → Lens.Little (run y) mark ε → Lens.Meets (run y) i:=by
  obtain ⟨g,hg,_⟩:=Lens.attach hi
  obtain ⟨ε,hε,he⟩:=hg.reach hi
  have hm:=hc.valid.keep hc.nonflat
  rw [←hc.ready] at he
  have hn:ContinuousAt v x:=hm.fst.snd
  refine ⟨ε,hε,?_⟩
  filter_upwards [hm.eventually he,hm.fst.eventually_mem (Domain.within hi hc.side),hc.valid.stable,
    hn.eventually_ne hc.nonflat] with y a b c d ht hl hk
  rw [c.works d] at a
  exact ⟨_,hi,hg.prepend (a b ht hl hk).symm⟩
end Base
end Chambers.Rock.Reef