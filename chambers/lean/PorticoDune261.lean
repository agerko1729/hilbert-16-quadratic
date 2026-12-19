import PorticoClasp261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Local
open Hinge.Pier (Yard)
open FourCycles.Confinement (HasRay ZeroTrace Signed)
open RootsChart
open FourCycles.Confinement.Hopf (Half)
open FourCycles.Focus.General (D4 D6 D8 mode)
variable {H:Signed (field f) 0} {B:Half H} {r s:ℝ} {u:Data}
open Data (model score)
variable {z:Data} {e:ℝ} {d:Coeff}
lemma arc (h:Hill.Crest f u) (hz:score z<0) (hs:Hill.Strong u z) (ho:Solo f) (hn:¬Known f):
    ∀ᶠt in 𝓝[>] (0:ℝ),Data.Ember f (Data.slide u z t):=by
  let G:=glide z (model u) 0
  obtain ⟨r,hr,he⟩:=regular_arc (h.quill ho hn) hz h.2.2 hs ho
  have hv (t:ℝ) (ht:t∈Icc 0 r):Border f (G t):=by
    have hc:Continuous (fun e:ℝ=>glide z (model u) e t):=by unfold glide shunt;fun_prop
    apply Border.closed ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
    apply Eventually.frequently
    filter_upwards [he] with e he
    have hk:Continuous (fun g:Coeff=>glide z g e t):=by unfold glide;fun_prop
    apply (hk.tendsto (model u)).frequently
    refine ((enter h.2.1 ho (Data.yard h.1.base)).and_eventually he).mono ?_
    rintro g ⟨⟨ha,hj⟩,he⟩
    obtain ⟨hh,hp⟩:=he ha hj t ht
    exact ⟨hh.1,hh.2,hp⟩
  have hc:Tendsto (Data.slide u z) (𝓝 0) (𝓝 u):=by simpa [Data.slide] using (Data.cont_slide (u:=u) (z:=z)).tendsto 0
  have hd:Tendsto (fun t=>(model (Data.slide u z t),Data.delta z)) (𝓝 0) (𝓝 (model u,Data.delta z)):=
    ((Data.continuous.tendsto _).comp hc).prodMk_nhds tendsto_const_nhds
  have hi:=hc.eventually h.1.base.near
  filter_upwards [(eventually_eventually_nhds.mpr hi).filter_mono nhdsWithin_le_nhds,
    (hd.eventually hs).filter_mono nhdsWithin_le_nhds,Ioo_mem_nhdsGT hr] with t hi hs ht
  have hw (s:ℝ):G s=model (Data.slide u z s):=glide_plain
  have hg:=hi.self_of_nhds
  refine ⟨hg,by rw [moved,h.1.flat,zero_add];exact mul_neg_of_pos_of_neg ht.1 hz,hw _ ▸ hv _ ⟨ht.1.le,ht.2.le⟩,?_⟩
  apply hs (Data.yard hg)
  have hj:HasDerivAt G (Data.delta z) t:=by rw [←shunt_zero];exact lining 0 t
  refine draft (hw _) hj (Eventually.frequently ?_)
  filter_upwards [hi.filter_mono nhdsWithin_le_nhds,Ioo_mem_nhdsLT ht.1] with s hh hv'
  rw [hw s]
  exact (show Border f (model (Data.slide u z s)) from hw s ▸ hv s ⟨hv'.1.le,(hv'.2.trans ht.2).le⟩).alone (Data.yard hh) ho
end Local
end Chambers.Portico
