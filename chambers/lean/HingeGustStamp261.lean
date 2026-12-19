import HingeGustLimit261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {x y r:ℝ}
variable {d t s k h:ℝ}
variable {R ε:ℝ} {P:ℝ→Coeff} {a b:Coeff}
open Skies.Median.Haven (Bare)
namespace Ore
variable {A B D W N:ℝ}
variable {e i j:ℝ} {u v:ℝ×ℝ}
open FourCycles.Focus.General (mode D4 D6 F4 F6 order)
open FourCycles.Confinement (HasRay LyapOrder)
open Rock.Reef.Lens (Little)
open Ascend.Basin.Peak (tail tail_le)
open Gust (Vec coeff raw power)
variable {p q:Vec} {G:Set Plane}

def Strip (p:Vec) (t r:ℝ):=∀s∈Icc t 0,Land (coeff p s) ∧ Sheet (coeff p s) r
theorem strip (hl:p∈City) (hs:Sheet (raw p) r):∃t<0,∀ᶠq in 𝓝 p,Strip q t r:=by
  have ha:∀ᶠz:Vec×ℝ in 𝓝 (p,0),Land (coeff z.1 z.2) ∧ Sheet (coeff z.1 z.2) r:=by
    filter_upwards [(to_raw p).eventually hl.near,(to_raw p).eventually (hs.near hl (flat ..))] with z ha hb
    exact ⟨ha (pinned ..),hb (pinned ..).1⟩
  obtain ⟨U,hU,V,hV,hUV⟩:=mem_nhds_prod_iff.mp ha
  obtain ⟨u,v,hu,hv⟩:=mem_nhds_iff_exists_Ioo_subset.mp hV
  obtain ⟨t,ht,ht'⟩:=exists_between hu.1
  refine ⟨t,ht',?_⟩
  filter_upwards [hU] with q hq s hs
  exact hUV (a:=(q,s)) ⟨hq,hv ⟨ht.trans_le hs.1,hs.2.trans_lt hu.2⟩⟩
theorem Strip.active (hu:Strip p t r) (hk:Root p x) (hx:x≤r) (hs:s∈Ico t 0):Weak (coeff p s):=by
  have hh:=hu _ ⟨hs.1,hs.2.le⟩
  have ha:0<Gust.d p:=(land.mp hh.1).warm
  have hb:=Gust.strict ha hs.2 (fun u hu'=>(hu u ⟨hs.1.trans hu'.1,hu'.2⟩).2 x ⟨hk.1.pos,hx⟩)
  rw [Gust.start,show gap (raw p) 0 x=0 from hk.2] at hb
  exact ⟨hh.1,flat ..,x,hk.1.pos,hh.2.drop hx,hb⟩
theorem Strip.pull (hu:Strip p t r) (hk:Root p x) (hx:x≤r) (ht:t<0) (hj:shift p t∈Bad):p∈closure Bad:=by
  have ha(s:ℝ) (hs:s∈Ico t 0):=hu.active hk hx hs
  have hc:Continuous (coeff p):=coeff_cont.comp (continuous_const.prodMk continuous_id)
  have hg(s:ℝ) (hs:s∈Ico t 0):shift p s∈Bad:=by
    exact ⟨ha s hs,fun he=>hj.2 (transfer isPreconnected_Ico hc.continuousOn (fun z hz=>(ha z hz).active) hs ⟨le_rfl,ht⟩ he)⟩
  rw [←here p]
  exact mem_closure_of_tendsto ((path p).tendsto 0 |>.mono_left nhdsWithin_le_nhds)
    ((show ∀ᶠs in 𝓝[<] (0:ℝ),s∈Ioo t 0 from Ioo_mem_nhdsLT ht).mono fun _ hs=>hg _ ⟨hs.1.le,hs.2⟩)
theorem stamp (hl:p∈City) (hh:p∈closure Bad):∀ᶠq in 𝓝 p,Lows q→q∈closure Bad:=by
  by_contra! hn
  let V: Set Vec:={q|Lows q ∧ q∉closure Bad}
  obtain ⟨y,G,hy,hz⟩:=limit (B:=V) (fun _ h=>h.1) (mem_closure_iff_frequently.mpr hn) hl (bad_limit hl hh)
  obtain ⟨x,r,hx,hr,hp,hk⟩:=arrive hl hh
  obtain ⟨v,hv,hs⟩:=(sheet hl hy).widen hl hy.hit.1.pos
  let R:=max r v
  have ht:Sheet (raw p) R:=(le_total r v).elim (fun h=>by rw [show R=v from max_eq_right h];exact hs)
    (fun h=>by rw [show R=r from max_eq_left h];exact hp)
  have hx':x<R:=hr.trans_le (le_max_left ..)
  have hy':y<R:=hv.trans_le (le_max_right ..)
  obtain ⟨t,ht',hu⟩:=strip hl ht
  have hd:shift p t∈closure Bad:=by
    apply mem_closure_iff_frequently.mpr
    apply ((shift_cont t).tendsto p).frequently
    refine ((hk _ hx').and_eventually hu).mono ?_
    rintro q ⟨⟨hq,z,hz,hg⟩,hi⟩
    exact (wind hq ht' ⟨hz.1,hz.2.le⟩ hg hi).1
  have he:=at_bad hd (hu.self_of_nhds.active hy.hit hy'.le ⟨le_rfl,ht'⟩)
  have hv':∀ᶠq in 𝓝 p,Strip q t R ∧ shift q t∈Bad:=hu.and (((shift_cont t).tendsto p).eventually (open_bad.mem_nhds he))
  obtain ⟨q,⟨hg,hj⟩,⟨hp,hg'⟩,hr⟩:=(hz.and_eventually (((continuous_fst.tendsto (p,y)).eventually hv').and
    ((continuous_snd.continuousAt (x:=(p,y))).eventually_lt_const hy'))).exists
  exact hg.2 (hp.pull hj hr.le ht' hg')

end Ore

end Chambers.Hinge
