import HingeGustCity261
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

theorem wind (hp:p∈Bad) (ht:t<0) (hr:x∈Ioc 0 r) (he:gap (raw p) 0 x=0)
    (hu:∀s∈Icc t 0,Land (coeff p s) ∧ Sheet (coeff p s) r):
    shift p t∈Bad ∧ gap (coeff p t) 0 x<0:=by
  have hd:0<Gust.d p:=(land.mp hp.1.1).warm
  have hb (s:ℝ) (hs:s∈Ico t 0):gap (coeff p s) 0 x<0:=by
    have h:=Gust.strict hd hs.2 (fun u hu'=>(hu u ⟨hs.1.trans hu'.1,hu'.2⟩).2 x hr)
    rwa [Gust.start,he] at h
  have ha (s:ℝ) (hs:s∈Icc t 0):Weak (coeff p s):=by
    rcases hs.2.eq_or_lt with rfl|hh
    · rw [Gust.start];exact hp.1
    obtain ⟨hj,hk⟩:=hu _ hs
    exact ⟨hj,flat ..,x,hr.1,hk.drop hr.2,hb _ ⟨hs.1,hh⟩⟩
  have hc:Continuous (coeff p):=coeff_cont.comp (continuous_const.prodMk continuous_id)
  refine ⟨⟨ha _ ⟨le_rfl,ht.le⟩,fun hh=>hp.2 ?_⟩,hb _ ⟨le_rfl,ht⟩⟩
  rw [←Gust.start]
  exact transfer isPreconnected_Icc hc.continuousOn (fun s hs=>(ha s hs).active) ⟨le_rfl,ht.le⟩ ⟨ht.le,le_rfl⟩ hh
theorem draw (hl:p∈City) (hs:Sheet (raw p) r) {H:Coeff→Prop} (hH:∀ᶠg in 𝓝 (raw p),H g):
    ∃t<0,∀ᶠq in 𝓝 p,q∈Bad→∀x∈Ioc 0 r,gap (raw q) 0 x=0→
      shift q t∈Bad ∧ gap (coeff q t) 0 x<0 ∧ Sheet (coeff q t) r ∧ H (coeff q t):=by
  have ha:∀ᶠz:Vec×ℝ in 𝓝 (p,0),Land (coeff z.1 z.2) ∧ Sheet (coeff z.1 z.2) r ∧ H (coeff z.1 z.2):=by
    filter_upwards [(to_raw p).eventually hl.near,(to_raw p).eventually (hs.near hl (flat ..)),
      (to_raw p).eventually hH] with z ha hb hc
    exact ⟨ha (pinned ..),hb (pinned ..).1,hc⟩
  obtain ⟨U,hU,V,hV,hUV⟩:=mem_nhds_prod_iff.mp ha
  obtain ⟨u,v,hu,hv⟩:=mem_nhds_iff_exists_Ioo_subset.mp hV
  obtain ⟨t,ht,ht'⟩:=exists_between hu.1
  refine ⟨t,ht',?_⟩
  filter_upwards [hU] with q hq hp x hx he
  have hb(s:ℝ) (hs:s∈Icc t 0):=hUV (a:=(q,s)) ⟨hq,hv ⟨ht.trans_le hs.1,hs.2.trans_lt hu.2⟩⟩
  obtain ⟨hf,hg⟩:=wind hp ht' hx he (fun _ hs=>⟨(hb _ hs).1,(hb _ hs).2.1⟩)
  exact ⟨hf,hg,(hb t ⟨le_rfl,ht'.le⟩).2⟩
def Clip (q:Vec) (r:ℝ):=q∈Bad ∧ ∃x∈Ioo 0 r,gap (raw q) 0 x=0
theorem warmed (hl:p∈City) (hs:Sheet (raw p) r) (hj:∃ᶠq in 𝓝 p,Clip q r):0<power p:=by
  obtain ⟨t,ht,hg⟩:=draw hl hs (H:=fun _=>True) (.of_forall fun _=>trivial)
  have ha:∃ᶠq in 𝓝 p,0<power q+(Gust.d q^2+3*Gust.T₀ q^2)*t:=by
    refine (hj.and_eventually hg).mono ?_
    rintro q ⟨⟨hq,x,hx,he⟩,hh⟩
    rw [←Gust.linear,←shifted,jet]
    exact bad_pos (hh hq x ⟨hx.1,hx.2.le⟩ he).1
  have hc:Continuous (fun q:Vec=>power q+(Gust.d q^2+3*Gust.T₀ q^2)*t):=by
    unfold power first Gust.d Gust.T₀ T;fun_prop
  have hp:0≤power p+(Gust.d p^2+3*Gust.T₀ p^2)*t:=by
    by_contra! he
    obtain ⟨_,hh,hj⟩:=(ha.and_eventually (hc.continuousAt.eventually_lt_const he)).exists
    exact (hh.trans hj).false
  have hd:0<Gust.d p:=(land.mp hl).warm
  exact lt_of_le_of_lt hp (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (by positivity) ht))

end Ore

end Chambers.Hinge
