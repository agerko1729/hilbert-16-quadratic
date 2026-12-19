import PorticoBluff261
import PorticoHot261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Hill
open Data (heat score a b c d model pose Tower H P R)
variable {A B W s r l:ℝ} {u z:Data}
lemma no_fall (hz:vel g 0=0) (ho:∃ᶠw in 𝓝 g,Alone w) (hn:¬neutral g):¬Fall g:=by
  rintro ⟨x,hx,he,hd⟩
  have hh:Hit g x:=⟨hx,sub_eq_zero.mpr he⟩
  have hi:deriv (gap g) x<0:=hd.lt_of_ne fun h=>hn (Local.Unit.neutral ⟨hh,h⟩ hz)
  let K:=fun v:Coeff×ℝ=>((v.1,(0:Plane)),v.2)
  have hK:AnalyticAt ℝ K (g,x):=(analyticAt_fst.prod analyticAt_const).prod analyticAt_snd
  let G:=fun v:Coeff×ℝ=>gap v.1 v.2
  have h₁:=Ascend.Basin.Vale.passes ((field_eval ..).trans hz) hx
  have hG:AnalyticAt ℝ G (g,x):=h₁.1.comp_of_eq hK rfl
  obtain ⟨L,he,hL,hv,_⟩:=Fence.Two.implicit hG hh.2 hi.ne
  have hj:Tendsto (fun k:Coeff=>(k,L k)) (𝓝 g) (𝓝 (g,x)):=tendsto_id.prodMk_nhds (he ▸ hL.continuousAt.tendsto)
  obtain ⟨k,hk,hz,hh,hv⟩:=(ho.and_eventually (hv.and (hj.eventually
    ((hK.continuousAt.eventually h₁.2).and ((Local.near_slope hh hz).eventually_lt_const hi))))).exists
  exact (hk.slope ⟨hh,hz⟩).asymm hv
lemma high_spark (h:Tower u) (hv:heat u= -(1/5)) (hg:Guard (model u) K):Spark (model u) K:=by
  have he:Continuous peg:=by unfold peg Wheel.Wash.peg;fun_prop
  have hu:∀ᶠx in 𝓝 (0:ℝ),peg x∈inner K:=(he.tendsto 0).eventually ((inner_open hg.finiteSize.isClosed).mem_nhds hg.origin)
  obtain ⟨y,hy,hu⟩:=((eventually_mem_nhdsWithin (s:=Ioi (0:ℝ))).and (hu.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨B⟩:=(Local.weak u).sectionFlow
  have ht:ContinuousAt (fun x:ℝ=>(model u,x)) 0:=by fun_prop
  have hc:ContinuousAt (fun x=>x+x*Local.front B (model u,x)) 0:=
    continuousAt_id.add (continuousAt_id.mul ((Local.an_front B).continuousAt.comp_of_eq ht rfl))
  have hi:∀ᶠx in 𝓝 (0:ℝ),x+x*Local.front B (model u,x)<y:=hc.eventually_lt_const (by simpa using (show 0<y from hy))
  obtain ⟨x,hx,hv,he,ht⟩:=((Local.high_front h hv B).and ((eventually_mem_nhdsWithin (s:=Ioi (0:ℝ))).and
    ((hi.and (ht.eventually (Local.physical B (Local.weak u)))).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨hr,hg⟩:=ht Data.zero hv
  change ret (model u) x-x=_ at hg
  exact ⟨x,y,hr,sub_pos.mp (hg.trans_gt (mul_pos hv hx)),by linarith only [he,hg],hu⟩
lemma Horn (h:Tower u) (hv:heat u= -(1/5)) (hb:Border f (model u)) (ho:Solo f) (hn:¬neutral (model u)):Known f:=by
  apply Local.high_finish h hv _ ho hb
  intro hc
  obtain ⟨K,hg,hk,_⟩:=loop_guard (Data.home h.base) Data.rot hc
  have hh:Hot (model u) K:=fun p hp hv=>Data.trace.symm ▸ (guides h hg hk hp.1 hv).2
  exact no_fall Data.zero (hb.alone (Data.yard h.base) ho) hn
    (hh.fall (Data.home h.base) hg (high_spark h hv hg) Data.good h.hearth.unique)
lemma threat (h:Tower u) (hc:¬circuit (model u)) (hb:Border f (model u)) (ho:Solo f) (hn:¬Known f):
    ∃ᶠg in 𝓝 (model u),Compass.Threat g:=by
  intro hv
  obtain ⟨r,hr⟩:=hb.radian ho (Data.yard h.base) Data.trace hc
  have hm:∀ᶠg in 𝓝 (model u),Mild g:=by
    filter_upwards [hot_sky (Data.yard h.base) Data.trace hc hr,hv] with g hg hv he
    have hi:=hg he
    refine ⟨hi,fun hh=>?_⟩
    by_contra ht
    exact hv ⟨hh,hi.1.1,yard_dir hi.1,hi.claim he ht,he.2⟩
  exact hn (Data.aurora (sheltered hb Data.zero Data.trace hm) h.base hc ho h.flat.ge)
lemma clear (h:Tower u) (he:Branded (model u) 0):¬neutral (model u):=by
  refine (he.check ?_).2
  intro v _;have hj:=meter_scale 1 u v
  simp only [one_smul,h.flat,mul_zero] at hj;exact hj.le
lemma shines (h:Tower u) (hv:heat u= -(1/5)) (ho:Solo f)
    (he:∃ᶠv in 𝓝 u,Tower v ∧ Border f (model v) ∧ ¬circuit (model v)):Known f:=by
  by_contra hn
  have hi:∃ᶠk in 𝓝 (model u),Compass.Threat k:=by
    intro hk
    obtain ⟨_,⟨h,hb,hc⟩,hv⟩:=(he.and_eventually ((Data.continuous.tendsto u).eventually (eventually_eventually_nhds.mpr hk))).exists
    exact threat h hc hb ho hn hv
  apply hn
  exact Horn h hv (Border.closed (Data.continuous.tendsto u) (he.mono fun _ h=>h.2.1)) ho (clear h (Compass.burning h.hearth hi))
end Hill
end Chambers.Portico
