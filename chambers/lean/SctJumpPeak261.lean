import SctJumpLocal261

/-! Upper continuation at a collision of
    lower equilibria. Only the upper saddle
    can participate in a circuit. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Jump
open FourCycles Confinement
variable {u v : Site} {p : Params} {a : Site→Plane} {m : Plane} {f : Coeff}
def Dry (v : Site):=∀ y,y<0 → (decode v).R y≠0
theorem Dry.high (h : Dry v) (hp : (decode v).indefinite) (he : vel (F v) m=0) : 0<m.2:=by
  rcases lt_or_gt_of_ne (height hp _ he) with hy|hy
  · exact (h _ hy (null hp he).2).elim
  exact hy
theorem range_near (h : (decode v).indefinite) : ∀ᶠ w in 𝓝 v,(decode w).indefinite:=by
  filter_upwards [continuousAt_fst.fst.eventually_mem (Ioo_mem_nhds (show 0<v.1.1 from h.2.2.1) h.2.2.2),
    continuousAt_fst.snd.eventually_const_lt h.2.1,continuousAt_snd.fst.eventually_const_lt h.1] with w hq hC hA
  exact ⟨hA,hC,hq⟩
theorem network (N : Network f) : circuit f:=by
  obtain ⟨p,hp⟩:=N.inhabit
  have hoc {b c} (h : Relation.TransGen (graphOn f N.knots) b c):Relation.TransGen (edge f) b c:=by
    induction h with
    | single e => exact .single e.2.2
    | tail _ e ih => exact ih.tail e.2.2
  exact ⟨p,hoc (N.go _ hp _ hp)⟩
theorem Well.no_circuit (h : Well (decode v)) (hs : ¬circuit (F v)) :
    ∀ᶠ w in 𝓝 v,Dry w → ¬circuit (F w):=by
  apply Filter.mem_iff_ultrafilter.mpr
  intro l hl
  by_contra hn
  have ht : ∀ᶠ i in (l:Filter Site),Dry i ∧ circuit (F i):=by
    filter_upwards [Ultrafilter.eventually_not.mpr hn] with z hz
    push Not at hz
    exact hz
  apply hs
  apply Limit.local_circuit (Limit.well_upper h) closed_roof _
    ((works (v:=v) h.mode.2.2.1).tendsto.mono_left hl) (ht.mono fun _ h=>h.2)
  filter_upwards [ht,(range_near h.mode).filter_mono hl] with z hz hr _ hh t
  exact track hr (fun _ he _=>hz.1.high hr he) hh t

def Excess (v : Site):=(1+(decode v).A)*(decode v).θ<(decode v).β
theorem Bed.excess (h : Bed f u) (hv : v∈shell f u) : Excess v:=by
  have hm:=h.well hv
  have hq:=hm.mode.2.2.1
  have hA:=hm.mode.1
  have hb:=at_beta hq hA
  have hC:=at_theta hq hm.mode.2.2.2
  have hc : ContinuousAt (fun w:Site=>(decode w).β-(1+(decode w).A)*125*(decode w).k*(decode w).θ/32) v:=by
    have hk : ContinuousAt (fun w:Site=>(decode w).k) v:=continuousAt_const.sub continuousAt_fst.fst
    exact hb.sub (((((continuousAt_const.add continuousAt_snd.fst).mul continuousAt_const).mul hk).mul hC).div_const _)
  have he:=hv_near hv hc (fun _ hw=>sub_nonneg.mpr (h.pressure hw).2.le)
  have ht:=hm.bound.1.2.2.2
  have hk:=(decode v).k_gt hm.bound.1.2.1
  unfold Excess
  linarith only [he,mul_pos (mul_pos (by linarith only [hA]:0<1+(decode v).A) ht)
      (show 0<125*(decode v).k-32 by linarith only [hk])]

structure Peak (v : Site) (a : Site→Plane) : Prop where
  well : Well (decode v)
  excess : Excess v
  height : 0<(a v).2
  eval : (decode v).field.eval (a v)=0
  pos : 0<(decode v).field.det (a v)
  trace : (decode v).field.trace (a v)≤0
  trace_eq : (decode v).field.trace (a v)=0 ↔ (decode v).α=0
  smooth : AnalyticAt ℝ a v
  solve : ∀ᶠ w in 𝓝 v,vel (F w) (a w)=0
theorem peak (h : Well (decode v)) (he : Excess v) : ∃ a,Peak v a:=by
  obtain ⟨m,hy,_,hz,hd,ht,ha,_,_⟩:=limiting_mark _ h.bound
  have hq : 0<v.1.1:=h.mode.2.2.1
  obtain ⟨b,hb,hb',hh,_⟩:=Ascend.Shelf.branch (v:=raised v) hq hy
    (by rw [lower];exact hz) (by rw [lower];exact hd)
  refine ⟨b ∘ raised,h,he,?_,?_,?_,?_,?_,hb'.comp (rise hq),?_⟩
  all_goals first
    | simpa only [comp_apply,hb]
    | simpa only [lower,Ascend.evalu,comp_apply,F] using ((rise hq).continuousAt.eventually hh)
theorem others (hb : Confinement.Bounds (decode v)) (he : (decode v).field.eval m=0)
    (hy : 0<m.2) (hd : 0<(decode v).field.det m) :
    ∀ z,0≤z.2 → z≠m → (decode v).field.eval z=0 → (decode v).field.det z<0:=by
  obtain ⟨b,_,_,_,_,_,_,_,hs⟩:=limiting_mark _ hb
  have hh : m=b:=by by_contra hn;exact hd.not_gt (hs m hy.le hn he)
  rw [hh];exact hs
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
  have he : m=a v:=by
    by_contra hn
    rcases le_or_gt 0 m.2 with hy|hy
    · exact hd.not_gt (others k.well.bound k.eval k.height k.pos _ hy hn hm.1)
    exact hd.ne' ((Ascend.determinant ..).trans (k.well.lower hy ((Ascend.evalu ..).symm.trans hm.1)))
  rwa [he] at hs

theorem bound_near (ha : 0<(decode v).α) : ∀ᶠ w in 𝓝 v,Confinement.Bounds (decode w):=by
  have hq:=k.q
  have hA:=k.well.mode.1
  have hc:=(at_theta hq k.well.mode.2.2.2)
  have hl : ContinuousAt (fun w:Site=>(1+(decode w).A)*(decode w).θ) v:=
    (continuousAt_const.add continuousAt_snd.fst).mul hc
  filter_upwards [(range_near k.well.mode),continuousAt_fst.fst.eventually_lt_const k.well.bound.1.2.1,
    continuousAt_snd.fst.eventually_const_lt k.well.bound.2.1,
    (at_alpha hq hA).eventually_const_lt ha,hl.eventually_lt (at_beta hq hA) k.excess] with w hp hq hA ha hb
  exact ⟨⟨hp.2.2.1,hq,hp.2.1.ne',Saddle.theta_pos _ hp⟩,hA,ha.le,hb.le⟩
theorem regular_near (ha : 0<(decode v).α) :
    ∀ᶠ w in 𝓝 v,Dry w → ¬circuit (F w) → Frame w a:=by
  have hz:=(works k.q).prodMk k.smooth.continuousAt
  have ht : tr (F v) (a v)<0:=(Ascend.trace ..).symm.trans_lt (k.tr_neg ha)
  have hd : 0<det (F v) (a v):=k.pos.trans_eq (Ascend.determinant ..)
  filter_upwards [k.bound_near ha,range_near k.well.mode,
    k.smooth.eventually_analyticAt,eventually_eventually_nhds.mpr k.solve,
    hz.eventually (Zeros.det_continuous.continuousAt.eventually_const_lt hd),
    hz.eventually (Zeros.tr_continuous.continuousAt.eventually_lt_const ht)] with w hb hp hs he hd ht hx hc
  have hy:=hx.high hp he.self_of_nhds
  refine ⟨hp,⟨⟨he.self_of_nhds,hd,?_⟩,ht⟩,hc,hy,hs,he⟩
  intro n hn hn'
  exact (Ascend.determinant ..).symm.trans_lt (others hb ((Ascend.evalu ..).trans he.self_of_nhds)
    hy (hd.trans_eq (Ascend.determinant ..).symm) n (hx.high hp hn).le hn' ((Ascend.evalu ..).trans hn))
theorem stable (ha : 0<(decode v).α) (hc : ¬circuit (F v)) :
    ∀ᶠ w in 𝓝 v,Dry w → Frame w a:=by
  filter_upwards [k.regular_near ha,k.well.no_circuit hc] with w hw hc hh
  exact hw hh (hc hh)
end Peak
end Chambers.Sct.Jump
