import QuayAbove261
import QuayFar261
import ReedLane261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Quay
open FourCycles Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
open Ascend.Basin.Vale (Pin echo)
variable {p:Params} {m:Plane} {x y s t l r L I J:ℝ} {a:Patch→Plane} {u v d:Patch} {f:Coeff}
open Sct.Jump (Site Node F decode D dr dr_eq Hit returns window)
open Sct.Jump.Shoal.Keel (Shelf Visits)
open Sct.Jump (B Knot)
open Sct.Jump.Wire.Flex (Panel)
variable {c:Knot v} {z:ℝ}

theorem sole (k:Peak v a):∀ᶠ w in 𝓝 v,Corners.Room (F w) (a w):=by
  have hd:ContinuousAt (fun w=>det (F w) (a w)) v:=Zeros.det_continuous.continuousAt.comp
    (k.works.prodMk k.smooth.continuousAt)
  filter_upwards [k.solve,hd.eventually_const_lt k.room.det,continuousAt_fst.fst.eventually_lt_const k.sound.dn,
    continuousAt_fst.snd.eventually_const_lt (k.sound.toArea.negative_C k.sound.dn)] with w he hd hq hc
  exact ⟨Corners.ChamberTag hq hc rfl rfl rfl,he,hd⟩
open Sct.Jump.Reed (lane begin analytic derivative)
theorem sign (p:Panel v c) (hp:0<fderiv ℝ p.gap v B.2):∀ᶠ t in 𝓝 (0:ℝ), SignType.sign (p.gap (lane v t))=SignType.sign t:=by
  have he:HasFDerivAt p.gap (fderiv ℝ p.gap v) (lane v 0):=by rw [begin];exact p.analytic.differentiableAt.hasFDerivAt
  have hd:=he.comp_hasDerivAt 0 (derivative v 0)
  simpa only [comp_apply,sub_zero] using eventually_nhdsWithin_sign_eq_of_deriv_pos
    (hd.deriv.trans_gt hp) (by rw [comp_apply,begin,p.zero])
theorem visits (hm:Corners.Room (F v) (a v)) (hy:0<(a v).2) {G:Set Plane} (hg:(decode v).field.PeriodicOrbit G) (hh:m∈G) (_hn:0<m.2):
    ∃ x,Visits a v m x:=by
  have he:=(Ascend.evalu ..).trans hm.zero
  have hs:=hm.surround hg
  obtain ⟨b,_,hb,hb'⟩:=launches hg hs
  have h:Hit a v (b true):=⟨he,hy,disk_return hg hs he (horiz _) hb (hb' true) _ ⟨hb,le_rfl⟩,
    periodic_fixed hg hs he (horiz _) hb (hb' true)⟩
  exact ⟨b true,h,(hg.eq_of_mem h.periodic (hb' true) h.launch_mem) ▸ hh⟩

theorem down (h:Hit a v y) (hx:0<x) (hy:x<y) (hp:0<D a (x,v)):∃ z,x<z ∧ Drop a v z:=by
  have hr:Shelf a v y:=disk_return h.periodic h.surrounds h.zero (horiz _) h.ray.pos h.launch_mem
  obtain ⟨z,hz,he,hd⟩:=FourCycles.One.Stable.find_cross false (f:=δ (decode v) (a v)) hy
    (fun _ ht=>((hr _ ⟨hx.trans_le ht.1,ht.2⟩).regular h.zero).1.sub analyticAt_id)
    ⟨hp.le,(sub_eq_zero.mpr h.fix).le⟩
  refine ⟨z,hz.1.lt_of_ne ?_,⟨h.zero,h.pos,hr _ ⟨hx.trans_le hz.1,hz.2⟩,sub_eq_zero.mp he⟩,hd⟩
  exact fun hh=>hp.ne' (hh.symm ▸ he)
variable {ι:Type*} {l:Ultrafilter ι} {b:ι→Site} {r:ι→ℝ}
theorem stable_down (k:Peak v a) (hx:0<x) (hb:Tendsto b l (𝓝 v)) (hs:∀ᶠ i in (l:Filter ι),x≤r i ∧ Drop a (b i) (r i)):
    ∃ y,Tendsto r l (𝓝 y) ∧ x≤y ∧ Drop a v y:=by
  obtain ⟨y,hy,hr⟩:=k.down_limit hb (hs.mono fun _ h=>h.2)
  have hxy:=ge_of_tendsto hy (hs.mono fun _ h=>h.1)
  have h:=hr.resolve_left (fun e=>(hx.trans_le hxy).ne' e.1)
  have ht:=hy.prodMk_nhds hb
  have hd:∀ᶠ i in (l:Filter ι),dr a (r i,b i)≤0:=by
    filter_upwards [hs,ht.eventually (k.at_hit h).eventually_analyticAt] with i hi hh
    exact (dr_eq hh.differentiableAt).trans_le hi.2.2
  exact ⟨y,hy,hxy,h,(dr_eq (k.at_hit h).differentiableAt).symm.trans_le
    (le_of_tendsto ((k.at_slope h).continuousAt.tendsto.comp ht) hd)⟩

theorem forces (k:Peak v a) (p:Panel v c) (hp:0<fderiv ℝ p.gap v B.2)
    (hx:0<x) (hs:Shelf a v x) (hl:0<D a (x,v)):∃ y,x≤y ∧ Drop a v y:=by
  obtain ⟨P,hP,he⟩:=far k p.S.info.solve.self_of_nhds hs
  have hQ:P ∩ {z:Plane|0<z.2}∈𝓝 (p.S.a v):=inter_mem hP (continuousAt_snd.eventually_const_lt p.S.info.positive)
  have ht:Tendsto (lane v) (𝓝[>] 0) (𝓝 v):=by simpa only [begin] using (analytic v 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ha:∀ᶠ t in 𝓝[>] (0:ℝ),∃ y,x≤y ∧ Drop a (lane v t) y:=by
    filter_upwards [eventually_mem_nhdsWithin,(sign p hp).filter_mono nhdsWithin_le_nhds,ht.eventually he,
      ht.eventually (p.emits hQ),ht.eventually (sole k),ht.eventually (k.smooth.continuousAt.snd.eventually_const_lt k.height),
      ht.eventually ((Peak.ca k (hs x ⟨hx,le_rfl⟩)).eventually_const_lt hl)] with t ht hf he hu hm ha hd
    obtain ⟨G,hG,u,hg,hu⟩:=hu (sign_eq_one_iff.mp (hf.trans (sign_pos ht)))
    obtain ⟨z,hz⟩:=visits hm ha hG hg hu.2
    obtain ⟨y,hy,hv⟩:=down hz.choose hx (he u hu.1 z hz) hd
    exact ⟨y,hy.le,hv⟩
  let l:=Ultrafilter.of (𝓝[>] (0:ℝ))
  obtain ⟨r,hr⟩:=(ha.filter_mono (Ultrafilter.of_le _)).choice
  obtain ⟨y,_,hy⟩:=stable_down (l:=l) k hx (ht.mono_left (Ultrafilter.of_le _)) hr
  exact ⟨y,hy⟩

end Chambers.Quay
