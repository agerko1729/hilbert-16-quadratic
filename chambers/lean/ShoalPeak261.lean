import ShoalNetwork261

/-! In a split well all returns about positive equilibria
    belong to the moving upper branch. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
variable {p:Params}
structure Peak (v : Site) (a : Site→Plane) : Prop where
  well : High (decode v)
  excess : Excess v
  height : 0<(a v).2
  eval : (decode v).field.eval (a v)=0
  pos : 0<(decode v).field.det (a v)
  trace : (decode v).field.trace (a v)≤0
  trace_eq : (decode v).field.trace (a v)=0 ↔ (decode v).α=0
  smooth : AnalyticAt ℝ a v
  solve : ∀ᶠ w in 𝓝 v,vel (F w) (a w)=0
theorem peak (h : High (decode v)) (he : Excess v) : ∃ a,Peak v a:=by
  obtain ⟨m,hy,_,hz,hd,ht,ha,_,_⟩:=limiting_mark _ h.bound
  have hq : 0<v.1.1:=h.mode.2.2.1
  obtain ⟨b,hb,hb',hh,_⟩:=Ascend.Shelf.branch (v:=raised v) hq hy
    (by rw [lower];exact hz) (by rw [lower];exact hd)
  refine ⟨b ∘ raised,h,he,?_,?_,?_,?_,?_,hb'.comp (rise hq),?_⟩
  all_goals first
    | simpa only [comp_apply,hb]
    | simpa only [lower,Ascend.evalu,comp_apply,F] using ((rise hq).continuousAt.eventually hh)
namespace Peak
variable (k : Peak v a)
include k
theorem q : 0<v.1.1:=k.well.mode.2.2.1
theorem tr_neg (ha : 0<(decode v).α): (decode v).field.trace (a v)<0:=
  k.trace.lt_of_ne fun e=>ha.ne' (k.trace_eq.mp e)
theorem surrounds (G : Set Plane) (hg : (decode v).field.PeriodicOrbit G) :
    Surrounds G (a v):=by
  obtain ⟨m,hm,hs,_⟩:=periodic_orbit_mark hg
  have hd:=good_det hm

  have he:m=a v:=by
    by_contra hn
    exact hd.not_gt (others k.well.bound k.eval k.height k.pos _ (k.well.upper hg hs).le hn hm.1)
  rwa [he] at hs
theorem finite (hs:0<(decode v).α) (hw:Wet v):¬badFinite (F v):=by
  rintro ⟨m,he,hd|⟨hd,ht⟩⟩
  · exact k.well.simple hw _ he hd
  rcases le_or_gt 0 m.2 with hy|hy
  swap;exact (k.well.warm he hy).ne' ht
  by_cases h:m=a v
  · subst m;exact (k.tr_neg hs).ne ((Ascend.trace ..).trans ht)
  exact hd.not_gt ((Ascend.determinant ..).symm.trans_lt
    (others k.well.bound k.eval k.height k.pos _ hy h ((Ascend.evalu ..).trans he)))
end Peak

theorem environment (k:Peak v a):∀ᶠ w in 𝓝 v,0≤(decode w).α → Peak w a:=by
  have hz:=(works k.q).prodMk k.smooth.continuousAt
  have hd:0<det (F v) (a v):=k.pos.trans_eq (Ascend.determinant ..)
  have hc:ContinuousAt (fun w:Site=>(1+(decode w).A)*(decode w).θ) v:=
    (continuousAt_const.add continuousAt_snd.fst).mul (at_theta k.q k.well.mode.2.2.2)
  have ht:Continuous (fun w:Site=>1+2*w.1.1):=by fun_prop
  filter_upwards [ht.continuousAt.eventually_lt continuousAt_snd.fst k.well.tall,
    k.smooth.continuousAt.snd.eventually_const_lt k.height,range_near k.well.mode,continuousAt_fst.fst.eventually_lt_const k.well.bound.1.2.1,
    continuousAt_snd.fst.eventually_const_lt k.well.bound.2.1,
    hc.eventually_lt (at_beta k.q k.well.mode.1) k.excess,
    k.smooth.eventually_analyticAt,eventually_eventually_nhds.mpr k.solve,
    hz.eventually (Zeros.det_continuous.continuousAt.eventually_const_lt hd)] with w hh hy hp hq hA hb hs he hd ha
  have ht:Bounds (decode w):=⟨⟨hp.2.2.1,hq,hp.2.1.ne',Saddle.theta_pos _ hp⟩,hA,ha,hb.le⟩
  have hw:High (decode w):=⟨hp,ht,hh⟩
  have hd':0<(decode w).field.det (a w):=hd.trans_eq (Ascend.determinant ..).symm
  have he':(decode w).field.eval (a w)=0:=(Ascend.evalu ..).trans he.self_of_nhds
  obtain ⟨m,_,_,_,_,hl,hr,_,hk⟩:=limiting_mark _ ht
  have hn:a w=m:=by by_contra hn;exact hd'.not_gt (hk _ hy.le hn he')
  exact ⟨hw,hb,hy,he',hd',by rwa [hn],by rwa [hn],hs,he⟩


def Place (v:Site):=(decode v).indefinite ∧ High (decode v) ∧ Excess v ∧ Wet v ∧ 0<(decode v).α
structure Frame (v:Site) (a:Site→Plane):Prop extends Peak v a where
  wet:Wet v
  strong:0<(decode v).α
  safe:¬circuit (F v)

theorem Place.make (h:Place v) (hc:¬circuit (F v)):∃ a,Frame v a:=by
  obtain ⟨a,k⟩:=peak h.2.1 h.2.2.1
  exact ⟨a,k,h.2.2.2.1,h.2.2.2.2,hc⟩
theorem Frame.place (h:Frame v a):Place v:=⟨h.well.mode,h.well,h.excess,h.wet,h.strong⟩
theorem Peak.regular_near (k:Peak v a) (ha:0<(decode v).α):
    ∀ᶠ w in 𝓝 v,Wet w → ¬circuit (F w) → Frame w a:=by
  filter_upwards [environment k,(at_alpha k.q k.well.mode.1).eventually_const_lt ha] with w h ha hw hc
  exact ⟨h ha.le,hw,ha,hc⟩
theorem Peak.place (k:Peak v a):∀ᶠ w in 𝓝 v,Place w → F w∈U → Frame w a:=by
  filter_upwards [environment k] with w h hw hu
  exact ⟨h hw.2.2.2.2.le,hw.2.2.2.1,hw.2.2.2.2,fun hc=>no_event hu (.inr (.inr (.inr hc)))⟩
theorem Peak.stable (k:Peak v a) (ha:0<(decode v).α) (hc:¬circuit (F v)):
    ∀ᶠ w in 𝓝 v,Wet w → Frame w a:=by
  filter_upwards [environment k,(at_alpha k.q k.well.mode.1).eventually_const_lt ha,k.well.no_circuit hc]
    with w h ha hc hw
  exact ⟨h ha.le,hw,ha,hc (h ha.le).well⟩
namespace Frame
variable (k:Frame v a)
include k
theorem q:0<v.1.1:=k.toPeak.q
theorem range:(decode v).indefinite:=k.well.mode
theorem zero:(decode v).field.eval (a v)=0:=k.eval
theorem tr_neg:(decode v).field.trace (a v)<0:=k.toPeak.tr_neg k.strong
theorem stable:∀ᶠ w in 𝓝 v,Frame w a:=by
  filter_upwards [k.toPeak.stable k.strong k.safe,k.wet.near k.q] with w he hw using he hw
end Frame
end Chambers.Sct.Jump.Shoal
