import StrandFocal261
import AscendWeakCut261

/-! The outer launch shrinks precisely at an attracting
    order-two weak focus. In every other case a fixed
    annulus has strict inward and outward displacements. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Fade
open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
theorem ca (k:Peak v a) (hx:HasRay (decode v).field (a v) x):ContinuousAt (fun w=>D a (x,w)) v:=
  (k.at_ray hx).1.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
theorem shrinks (h:Rain f u a v 0) (hz:(decode v).α=0):¬Push v a:=by
  intro hp
  obtain ⟨r,hr,hu⟩:=tiny h.peak hz
  obtain ⟨t,ht,ht'⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 r from Ioo_mem_nhdsGT hr).and hp).exists
  have hc:=ca h.peak (hu.self_of_nhds t ⟨ht.1,ht.2.le⟩)
  have hd:∀ᶠ w:Node in 𝓝 (0,v),w.1<t ∧ 0<D a (t,w.2) ∧ ∀ s∈Ioc 0 r,HasRay (decode w.2).field (a w.2) s:=
    ((continuousAt_fst (p:=((0,v):Node))).eventually_lt_const ht.1).and ((continuousAt_snd (p:=((0,v):Node))).eventually ((hc.eventually_const_lt ht').and hu))
  obtain ⟨w,⟨ho,_⟩,ha,hb,hh⟩:=(h.some.and_eventually hd).exists
  exact (ho.far ha (fun s hs=>hh _ ⟨ho.hit.ray.pos.trans_le hs.1,hs.2.trans ht.2.le⟩)).not_gt hb

def Quint (v:Site):=(decode v).α=0 ∧ score (decode v)=0 ∧ (decode v).pStar<(decode v).p
theorem vanishes (h:Rain f u a v 0) (hb:Bed f u) (hv:v∈shell f u) (hz:(decode v).α=0):Quint v:=by
  obtain ⟨hp,hs⟩:=limits hb hv
  have hn:=shrinks h hz
  have he:=hs.eq_of_not_lt (fun he=>hn (positive h.peak hz he))
  refine ⟨hz,he.symm,hp.lt_of_ne ?_⟩
  intro hh
  have hk:=(decode v).k_gt h.peak.well.bound.1.2.1
  have hg:=(focus h.peak hz).2.septic (sub_eq_zero.mp he.symm) hh.symm hk.ne'
  exact hn (pushes h.peak hz hg (by linarith only [hk]))

def Band (a:Site→Plane) (v:Site) (l r:ℝ):=
  0<l ∧ l<r ∧ (∀ t∈Ioc 0 r,HasRay (decode v).field (a v) t) ∧ 0<D a (l,v) ∧ D a (r,v)<0

theorem annulus (h:Rain f u a v x) (hz:(decode v).α=0) (hs:0<score (decode v)):
    ∃ l r,∀ᶠ w in 𝓝 v,Band a w l r:=by
  have hp:=positive h.peak hz hs
  have hd:=h.exits.resolve_left (fun hh=>shrinks (hh.1 ▸ h) hz hp)
  have hx:=hd.1.ray.pos
  obtain ⟨s,hs',hh⟩:=tiny h.peak hz
  obtain ⟨l,hl,hl'⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 (min s x) from Ioo_mem_nhdsGT (lt_min hs' hx)).and hp).exists
  have h₁:=hl.2.trans_le (min_le_left s x)
  have h₂:=hl.2.trans_le (min_le_right s x)
  obtain ⟨r,hr,he,ht⟩:=Ascend.Last.right_window hd.1 ⟨hl.1,h₂.le⟩ hl'.ne'
  have hq:=h₂.trans hr
  have ha:=ca h.peak (ht _ (left_mem_Icc.mpr hq.le))
  have hb:=ca h.peak (ht _ (right_mem_Icc.mpr hq.le))
  have hc:=h.peak.window ht
  have he':D a (r,v)<0:=by
    refine lt_of_le_of_ne ?_ he
    by_contra! hn
    have hk:∀ᶠ w:Node in 𝓝 (x,v),w.1∈Ioo l r ∧ window a w.2 l r ∧ 0<D a (r,w.2):=
      (continuousAt_fst.eventually_mem (Ioo_mem_nhds h₂ hr)).and
        ((continuousAt_snd (p:=((x,v):Node))).eventually (hc.and (hb.eventually_const_lt hn)))
    obtain ⟨w,⟨ho,_⟩,hh,hf,hg⟩:=(h.some.and_eventually hk).exists
    exact (ho.far hh.2 (fun t ht=>hf t ⟨hh.1.le.trans ht.1,ht.2⟩)).not_gt hg
  refine ⟨l,r,?_⟩
  filter_upwards [hh,hc,ha.eventually_const_lt hl',hb.eventually_lt_const he'] with w hh hc hl' hr'
  refine ⟨hl.1,hq,?_,hl',hr'⟩
  intro t ht
  rcases le_total t l with hg|hg
  · exact hh _ ⟨ht.1,hg.trans h₁.le⟩
  exact hc t ⟨hg,ht.2⟩

theorem Band.in_U {l r:ℝ} (h:Band a v l r) (k:Frame v a) (hf:Fixed v):F v∈U:=by
  obtain ⟨hl,hr,hh,h₁,h₂⟩:=h
  have hc:ContinuousOn (scalar a v) (Icc l r):=fun t ht=>
    (((hh t ⟨hl.trans_le ht.1,ht.2⟩).regular k.zero).1.sub analyticAt_id).continuousAt.continuousWithinAt
  obtain ⟨y,hy,he⟩:=intermediate_value_Ioo' hr.le hc ⟨h₂,h₁⟩
  have hit:Hit a v y:=⟨k.zero,k.pos,hh _ ⟨hl.trans hy.1,hy.2.le⟩,sub_eq_zero.mp he⟩
  obtain ⟨s,hs,ht⟩:=((show ∀ᶠ s in 𝓝[>] (0:ℝ),s∈Ioo 0 l from Ioo_mem_nhdsGT hl).and
    ((sink_sign ⟨k.good hit,k.tr_neg⟩).filter_mono nhdsWithin_le_nhds)).exists
  exact k.pair_free hf (fun t ht=>hh t ⟨hs.1.trans_le ht.1,ht.2⟩) ⟨hs.2,hr⟩
    (ht (hh s ⟨hs.1,(hs.2.trans hr).le⟩)) h₁ h₂
end Chambers.Sct.Jump.Fade
