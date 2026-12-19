import SpringCross261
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
open Basin.Vale.Scalar (air air_pos channel channel_D stream_up)
open Tests (chart)
open FourCycles.Perko.Chart (scaled scaled_velocity periodic_energy y_velocity)
variable {L:Loop (chart p).field}
namespace Land
variable (h:Land f p M N m)
include h
theorem edge (hp:0<tr p.make m) {z:Plane} (hz:vel p.make z=0) (hd:det p.make z<0) (he:z.2=M):False:=by
  have ht:=h.family
  have hh:=ht.marked h.zero h.up hp
  have hk:=saddle_slope ht hz (he.symm ▸ ht.law.pos) hd
  rw [he] at hk
  have ha:ContinuousAt (fun v:ℝ×ℝ=>tide p v.1) (M,m.2):=(wet ht.law.pos).continuousAt.comp_of_eq continuousAt_fst rfl
  have hb:ContinuousAt (fun v:ℝ×ℝ=>tide p v.2) (M,m.2):=(wet h.up).continuousAt.comp_of_eq continuousAt_snd rfl
  have hm:=ht.center h.zero h.up hp
  rcases mul_pos_iff.mp hh with hw|hw
  · have hv:=ht.south hw.2 ht.active hm le_rfl (sub_pos.mp hw.1)
    obtain ⟨U,hU,V,hV,hUV⟩:=mem_nhds_prod_iff.mp (ha.eventually_lt hb hv)
    obtain ⟨l,r,h₀,hr⟩:=mem_nhds_iff_exists_Ioo_subset.mp hU
    obtain ⟨c,hc,hk⟩:=((hk.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT h₀.1)).exists
    have hf:∀ᶠt in 𝓝 (0:ℝ),well (slide p N t) c<0:=(varying p N c).continuousAt.eventually_lt_const
      (by simpa only [begin] using hc.1 hk.2)
    obtain ⟨w,hc,hu,hv⟩:=(h.here.and_eventually (prod_mem_nhds hf (continuousAt_snd.eventually hV))).exists
    obtain ⟨y,hy,hn,hr',he⟩:=(ht.moves w.1).below hw.2 hc.1
    rw [stable_tide] at hr'
    rcases le_or_gt y c with he'|he'
    · exact hu.not_ge (he c ⟨he',hk.2.trans hn⟩).le
    exact hr'.not_gt (hUV (a:=(y,w.2.2)) ⟨hr ⟨hk.1.trans he',hy.trans h₀.2⟩,hv⟩)
  have hv:=ht.north hw.2 hm ht.active le_rfl (sub_neg.mp hw.1)
  obtain ⟨U,hU,V,hV,hUV⟩:=mem_nhds_prod_iff.mp (hb.eventually_lt ha hv)
  obtain ⟨l,r,h₀,hr⟩:=mem_nhds_iff_exists_Ioo_subset.mp hU
  obtain ⟨c,hc,hk⟩:=((hk.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT h₀.2)).exists
  have hf:∀ᶠt in 𝓝 (0:ℝ),0<well (slide p N t) c:=(varying p N c).continuousAt.eventually_const_lt
    (by simpa only [begin] using hc.2 hk.1)
  obtain ⟨w,hc,hu,hv⟩:=(h.here.and_eventually (prod_mem_nhds hf (continuousAt_snd.eventually hV))).exists
  obtain ⟨y,hy,hn,hr',he⟩:=(ht.moves w.1).above hw.2 hc.1
  rw [stable_tide] at hr'
  rcases le_or_gt c y with he'|he'
  · exact hu.not_ge (he c ⟨hn.trans hk.1,he'⟩).le
  exact hr'.not_gt (hUV (a:=(y,w.2.2)) ⟨hr ⟨h₀.1.trans hy,he'.trans hk.2⟩,hv⟩)
theorem hot (hp:0<tr p.make m) {z:Plane} (hz:z∈Fleet.Danger p) (hy:0<z.2):0<tr p.make z:=
  hz.2.2.lt_of_ne fun he=>h.edge hp hz.1 hz.2.1 (h.family.hopf hz.1 hy he.symm).1
end Land
end Chambers.Rock.Spring