import SpringShore261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Spring
open Offset (Raw)
open FourCycles Confinement One.Stable Ascend
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
open Surge.Fold (Book point)
open Surge.Fold.Book (W V)
open Ascend.Basin.Shove (Key)
variable {f:Coeff} {p:Raw} {m:Plane} {G:Set Plane} {x y s t M N:ℝ} {v:Key}
open Chambers.Affine
namespace Slope
variable {r:ℝ} {z:Plane}
theorem belowWell (h:Land f p M N m) (hw:0<gate N p.B M) (hx:x∈Ico M m.2):0≤well p x:=by
  by_contra! hn
  have he:∀ᶠt in 𝓝 (0:ℝ),well (slide p N t) x<0:=(varying p N x).continuousAt.eventually_lt_const
    (by simpa only [begin] using hn)
  obtain ⟨v,hv,ha,hb⟩:=(h.here.and_eventually (prod_mem_nhds he (continuousAt_snd.eventually_const_lt hx.2))).exists
  obtain ⟨u,hu,_,_,hc⟩:=(h.family.moves v.1).below hw hv.1
  exact ha.not_ge (hc x ⟨hu.le.trans hx.1,hb⟩).le
theorem aboveWell (h:Land f p M N m) (hw:gate N p.B M<0) (hx:x∈Ioc m.2 M):well p x≤0:=by
  by_contra! hn
  have he:∀ᶠt in 𝓝 (0:ℝ),0<well (slide p N t) x:=(varying p N x).continuousAt.eventually_const_lt
    (by simpa only [begin] using hn)
  obtain ⟨v,hv,ha,hb⟩:=(h.here.and_eventually (prod_mem_nhds he (continuousAt_snd.eventually_lt_const hx.1))).exists
  obtain ⟨u,hu,_,_,hc⟩:=(h.family.moves v.1).above hw hv.1
  exact ha.not_ge (hc x ⟨hb,hx.2.trans hu.le⟩).le
theorem order (h:Land f p M N m) (hz:Hot p r z):
    (m.2<z.2 ∧ 0<gate N p.B M) ∨ (z.2<m.2 ∧ gate N p.B M<0):=by
  have ha:=h.family.marked hz.zero hz.y hz.heat
  have hb:=saddle_slope h.family hz.zero hz.y hz.det
  rcases mul_pos_iff.mp ha with hp|hp
  · left;refine ⟨lt_of_not_ge fun hn=>?_,hp.2⟩
    obtain ⟨a,ha,hk⟩:=((hb.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT (sub_pos.mp hp.1))).exists
    exact (ha.1 hk.2).not_ge (belowWell h hp.2 ⟨hk.1.le,hk.2.trans_le hn⟩)
  right;refine ⟨lt_of_not_ge fun hn=>?_,hp.2⟩
  obtain ⟨a,ha,hk⟩:=((hb.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT (sub_neg.mp hp.1))).exists
  exact (ha.2 hk.1).not_ge (aboveWell h hp.2 ⟨hn.trans_lt hk.1,hk.2.le⟩)
end Slope
end Chambers.Rock.Spring