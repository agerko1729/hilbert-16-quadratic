import SkiesHavenLimited261
import SkiesHavenSlip261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open Vale (Pin)
open FourCycles.Confinement (Signed)
open Vale.Germ (W gap)
variable {a:Patch→Plane} {H:Signed (field (model p)) (vertex p)}
theorem small_pos (h:Mark p):0<Vale.small p:=by
  have ha:=h.range.1
  have hf:=h.freq_pos
  have hu:=Hopf.pref_pos (Vale.anchor p) 2 (Vale.point_trace h)
  unfold Vale.small;positivity
theorem root_pos (h:Mark p) (ha:Pin p (vertex p) a) (H:Signed (field (model p)) (vertex p)):
    Vale.Germ.W (Vale.Germ.gap a H) (code p,0)=grade p*Vale.small p:=by
  have ht:=((Vale.Germ.limited_jets h ha H).self_of_nhds h.strength).2
  rwa [Vale.Germ.base h,form_code] at ht
theorem root_zero (h:Mark p) (ha:Pin p (vertex p) a) (H:Signed (field (model p)) (vertex p)):
    ∀ᶠ z:ℝ×Patch in 𝓝 (0,code p),Mark (form z.2)→Down (form z.2) z.1→Vale.Germ.W (Vale.Germ.gap a H) (z.2,z.1)=0:=by
  filter_upwards [Vale.Germ.limited_gap h ha H] with z he hv hr
  have hh:=he hr.1.ray.pos (Vale.depth_zero hv) hv.strength
  exact (mul_eq_zero.mp (hh.symm.trans (sub_eq_zero.mpr hr.1.fix))).resolve_left (pow_ne_zero _ hr.1.ray.pos.ne')

theorem Squall.fades (g:Squall v f p) (hi:Ideal v f p) (hn:¬Coast.Gust.Basis (-1) f) (hr:g.r=0):grade p=0:=by
  have h:=hi.toMark
  obtain ⟨a,ha⟩:=Vale.pin h
  obtain ⟨H⟩:=(Vale.point_trace h).sectionFlow
  have hu:=g.roots;rw [hr] at hu
  have hj:=(hu.prodMk_nhds g.params).eventually (root_zero h ha H)
  have hv:ContinuousAt (Vale.Germ.W (Vale.Germ.gap a H)) (code p,0):=
    (Vale.Germ.W_smooth (Vale.Germ.gap_reg h ha H) 1).continuousAt
  have hs:=hv.tendsto.comp (g.params.prodMk_nhds hu)
  have hz:Vale.Germ.W (Vale.Germ.gap a H) (code p,0)=0:=tendsto_nhds_unique hs
    (tendsto_const_nhds.congr' (hj.mono fun n hn' => (hn' ((g.joins n).sector hn).1 (g.down n)).symm))
  rw [root_pos h ha H] at hz
  exact (mul_eq_zero.mp hz).resolve_right (small_pos h).ne'
theorem root_core (h:Mark p) (ha:Pin p (vertex p) a) (H:Signed (field (model p)) (vertex p)):
    ∀ᶠ z:ℝ×Patch in 𝓝 (0,code p),Vale.depth z.2=0→5≤Focused.strength (form z.2)→
    0<z.1→Vale.Germ.W (Vale.Germ.gap a H) (z.2,z.1)<0→Vale.Core (form z.2) (vertex (form z.2)) z.1:=by
  have hh:ContinuousAt (fun z:Patch×ℝ=>(z.2,z.1)) (code p,0):=by fun_prop
  obtain ⟨T,hT,hr⟩:=Motion.duration (hh.eventually (Vale.Germ.physical h ha H))
  filter_upwards [continuousAt_snd.eventually hr,continuousAt_snd.eventually (Vale.bud_near h ha),
    continuousAt_fst.eventually_mem (Iio_mem_nhds hT),Vale.Germ.limited_gap h ha H] with z hz hv hT hi hd he hp ht
  refine ⟨hp,?_,(hi hp hd he).trans_lt (mul_neg_of_pos_of_neg (pow_pos hp _) ht)⟩
  rw [←(hv hd).2]
  exact fun r hr=>(hz r ⟨hr.1.le,hr.2.trans hT.le⟩ hr.1).1
end Chambers.Skies.Median.Haven