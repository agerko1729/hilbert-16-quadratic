import SctJumpEdge261

/-! The moving well stays simple, and any
    degenerate finite zero is strictly on the
    opposite side of the transverse line. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Jump
open FourCycles Confinement
variable {u v : Site} {p : Params} {m : Plane} {f : Coeff} {y : ℝ}
theorem deep_bound (h : deep p) : Confinement.Bounds p:=
  bounds_of_beta_estimate _ h.1.2.1 h.1.1 h.1.2.2.2.2.1.le h.1.2.2.1.le h.2.le
theorem other_positive (h : Confinement.Bounds p) (hy : y<0)
    (hs : ∀ n, n.2<0 → p.field.eval n=0 → p.field.det n<0):0<p.R y:=by
  by_contra! hn
  have ht : Continuous (Rpoly p):=by unfold Rpoly;fun_prop
  have hu : 0<Rpoly p 0:=by simpa [Rpoly] using (estimates p h).2.2.2
  obtain ⟨t,ht',hr⟩:=((show ∀ᶠ t in 𝓝[<] (0:ℝ),t∈Ioo y 0 from Ioo_mem_nhdsLT hy).and
    ((ht.continuousAt.eventually_const_lt hu).filter_mono nhdsWithin_le_nhds)).exists
  rw [Rpoly_eq p ht'.2.ne] at hr
  have hc : ∀ s∈Icc y t,AnalyticAt ℝ p.R s:=by
    intro s hs
    have hs':=(hs.2.trans_lt ht'.2).ne
    have hq:=h.1.1
    apply ContDiffAt.analyticAt
    unfold Params.R Params.xNull;fun_prop (disch:=positivity)
  obtain ⟨r,hr,he,hd⟩:=One.Stable.find_cross true ht'.1 hc ⟨hn,(pos_of_mul_pos_left hr (sq_nonneg t)).le⟩
  have hz:=hr.2.trans_lt ht'.2
  have hp : p.field.eval (p.xNull r,r)=0:=by rw [p.field_nullcline hz.ne,he];rfl
  have hm:=hs _ hz hp
  rw [det_eq p hz.ne,←(slope_deriv p hz.ne).deriv] at hm
  exact hm.not_ge (mul_nonneg (neg_nonneg.mpr hz.le) hd)
theorem below (h : Place v) (hp : deep (decode v)) (hy : y<0) : 0<(decode v).R y:=by
  obtain ⟨_,m,hm,hs⟩:=h
  refine other_positive (deep_bound hp) hy (fun n hn he=>?_ )
  have hne : n≠m:=by rintro rfl;exact hn.not_gt hm
  rw [Ascend.determinant];apply hs.1.2.2 _ _ hne
  exact (Ascend.evalu ..).symm.trans he

theorem hv_near {p : Site→ℝ} {u : Site} {f : Coeff} (hv : v∈shell f u)
    (hc : ContinuousAt p v) (hp : ∀ w∈room f u,0≤p w) : 0≤p v:=by
  by_contra! hn
  obtain ⟨_,hw,ht⟩:=((mem_closure_iff_frequently.mp hv).and_eventually (hc.eventually_lt_const hn)).exists
  exact ht.not_ge (hp _ hw)
theorem at_R {g : Site→ℝ} (hq : 0<v.1.1) (hc : ContinuousAt g v) (he : g v≠0) :
    ContinuousAt (fun w=>(decode w).R (g w)) v:=by
  unfold Params.R Params.xNull decode
  fun_prop (disch:=positivity)
theorem at_alpha (hq : 0<v.1.1) (ha : 0<v.2.1) : ContinuousAt (fun w=>(decode w).α) v:=by
  unfold Params.α
  have he:=(at_R (g:=fun w=>(decode w).A) hq continuousAt_snd.fst ha.ne')
  exact he.neg.div (continuousAt_const.add continuousAt_snd.fst) (show 1+v.2.1≠0 by positivity)
theorem at_beta (hq : 0<v.1.1) (ha : 0<v.2.1) : ContinuousAt (fun w=>(decode w).β) v:=by
  unfold Params.β
  have he:=at_R (g:=fun _=>(-1:ℝ)) hq continuousAt_const (by norm_num)
  exact he.div (continuousAt_const.add continuousAt_snd.fst) (show 1+v.2.1≠0 by positivity)
theorem at_theta (hq : 0<v.1.1) (hp : v.1.1<1) : ContinuousAt (fun w=>(decode w).θ) v:=by
  have h:=sub_pos.mpr hp
  unfold Params.θ Params.k decode;fun_prop (disch:=positivity)

structure Well (p : Params) : Prop where
  mode : p.indefinite
  bound : Confinement.Bounds p
  opposite : ∀ t, t<0→0≤p.R t

theorem Bed.well (h : Bed f u) (hv : v∈shell f u):Well (decode v):=by
  obtain ⟨he,_,ha⟩:=h.skeleton hv
  have hw:=h.upper hv
  have hB:=at_beta hw.2.2.1 hw.1
  have hC:=at_theta hw.2.2.1 hw.2.2.2
  have hd : ContinuousAt (fun w:Site=>(decode w).β-(1+(decode w).A)*(decode w).θ) v:=
    hB.sub ((continuousAt_const.add continuousAt_snd.fst).mul hC)
  have hb:=hv_near hv hd (fun _ hw=>sub_nonneg.mpr (deep_bound (h.pressure hw)).2.2.2)
  have hA:=hv_near hv (at_alpha hw.2.2.1 hw.1) (fun _ hw=>(deep_bound (h.pressure hw)).2.2.1)
  refine ⟨hw,⟨⟨hw.2.2.1,(h.fixed.other he).1,hw.2.1.ne',Saddle.theta_pos _ hw⟩,?_,hA,sub_nonneg.mp hb⟩,?_⟩
  · change 1<v.2.1;linarith only [ha]
  intro t ht
  exact hv_near hv (at_R (g:=fun _=>t) hw.2.2.1 continuousAt_const ht.ne)
    (fun _ hz=>(below hz.2.2.1 (h.pressure hz) ht).le)

theorem null {m : Plane} (h : (decode v).indefinite) (hz : vel (F v) m=0) :
    m=((decode v).xNull m.2,m.2) ∧ (decode v).R m.2=0:=by
  have ht:=height h m hz
  have hh:=(Ascend.evalu (decode v) m).trans hz
  have hs:=congrArg Prod.snd hh
  rw [Params.field_eval] at hs
  have he:m=((decode v).xNull m.2,m.2):=by
    refine Prod.ext ?_ rfl
    rw [Params.xNull_eq];apply (eq_div_iff ht).mpr
    change m.1*m.2+(decode v).A/(1+2*(decode v).q)=0 at hs
    unfold Params.t;rw [div_eq_mul_inv] at hs;linarith only [hs]
  rw [he,Params.field_nullcline _ ht] at hh
  exact ⟨he,congrArg Prod.fst hh⟩
theorem Well.lower (h : Well (decode v)) (hm : m.2<0) (hz : vel (F v) m=0) : det (F v) m=0:=by
  obtain ⟨he,hR⟩:=null h.mode hz
  have hi : IsLocalMin (decode v).R m.2:=by
    filter_upwards [Iio_mem_nhds hm] with y hy
    exact hR.trans_le (h.opposite y hy)
  change det (Bautin.model _) m=0
  rw [←Ascend.determinant,he,det_eq _ hm.ne,←(slope_deriv _ hm.ne).deriv,hi.deriv_eq_zero,mul_zero]

end Chambers.Sct.Jump
