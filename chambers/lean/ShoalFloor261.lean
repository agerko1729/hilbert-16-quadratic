import ShoalPanel261

/-! A sufficiently low cutoff in e is inactive at any saddle loop. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
variable {p:Params}
namespace Wing
open Wire.Wing
variable {r N J H y b:ℝ} {v:Site} {m:Plane}
theorem excludes (h:Scale (decode v) r N J H) (hw:High (decode v))
    (hc:North v m) (s:Rail v m (-1) b):False:=by
  have hl:s.y 0<H^2:=by rw [s.initial];exact s.small.trans (h.high.trans_lt h.ok.lev)
  obtain ⟨t,ht,hy⟩:=s.crosses le_rfl hl (h.taller (hc.pos hw) (hc.rises hw))
  let z:=fun u:ℝ=>s.z (-u)
  have hm (u) (hu:u∈Icc 0 (-t)):0<(z u).2 ∧ (z u).2≤H^2:=by
    have hk: -u≤0:=neg_nonpos.mpr hu.1
    have hr:t≤ -u:=by linarith only [hu.2]
    exact ⟨(s.pos.trans_eq s.initial.symm).trans_le (s.anti.antitoneOn hk (show (0:ℝ)≤0 from le_rfl) hk),
      (s.anti.antitoneOn ht.le hk hr).trans_eq hy⟩
  have hd (u) (hu:u∈Icc 0 (-t)):HasDerivAt z ((decode v).field.eval (z u)) u:=by
    have he:=(s.ode (-u) (neg_nonpos.mpr hu.1)).scomp u (hasDerivAt_neg u)
    rw [scaled,smul_smul,neg_one_mul,neg_neg,one_smul] at he
    exact he
  let P:=Wire.Wing.wall (decode v) r H ∘ z
  have hi:P 0≤0:=by simp only [P,comp_apply,z,neg_zero,s.start];exact (h.bottom s.pos s.small).le
  have he:P (-t)<0:=Barriers.fence (fun u hu=>Wire.Wing.along (hd u hu) (hm u hu).1) hi
    (fun u hu=>h.down (hm u hu).1 (hm u hu).2) _ ⟨neg_pos.mpr ht,le_rfl⟩
  have hf:=s.down t ht
  rw [scaled,neg_one_smul] at hf
  have hfin:=h.finish (w:=s.z t) hy (neg_neg_iff_pos.mp hf)
  simp only [P,comp_apply,z,neg_neg] at he
  exact hfin.not_gt he
theorem no_circuit (h:Scale (decode v) r N J H) (hw:High (decode v)) :¬circuit (F v):=by
  intro he
  obtain ⟨m,hk,hh⟩:=hw.curl he
  obtain ⟨z⟩:=hk.curve hw hh
  have hp:ChamberSingleLoop.Profile (decode v):=⟨hw.mode.2.2.1,hw.bound.1.2.1,hw.bound.2.1,hw.mode.2.1,hw.bound.2.2.1⟩
  obtain ⟨c,_,he,_⟩:=z.retime (ChamberSingleLoop.region hp z)
  exact excludes h hw hk (of_knot c hk hw he (by norm_num)).some
theorem uniform {q C N:ℝ} (hq:0<q) (hu:q<1/3) (hp:0<C) (hn:2<N):
    ∃ E:ℝ,∀ w:Site,w.1=(q,C) → High (decode w) → w.2.1≤N → circuit (F w) → E<w.2.2.1:=by
  obtain ⟨r,hr,hr'⟩:=exists_between hu
  obtain ⟨J,hj,ht⟩:=large (C:=C) (N:=N) hr
  obtain ⟨B,hB⟩:=eventually_atTop.mp
    ((eventually_gt_atTop N).and (either (hq.trans hr) hr' J (by linarith)))
  have hg:0<big C:=by unfold big;positivity
  refine ⟨-big C*B^2,fun w he hw ha hc=>?_⟩
  by_contra! he'
  let S:= -w.2.2.1/big C
  have hs:B^2≤S:=(le_div_iff₀ hg).mpr (by linarith only [he'])
  have hs':0≤S:=(sq_nonneg B).trans hs
  let H:=Real.sqrt S
  have hh:H^2=S:=Real.sq_sqrt hs'
  have ho:B≤H:=by
    have := Real.sqrt_nonneg S
    nlinarith only [hs,hh,this]
  have hh':w.2.2.1= -big C*H^2:=by rw [hh];unfold S;field_simp
  have hk:Ready C q r N J H:=⟨hp,hq,hr,hr',hj,ht,hn,(hB H ho).1,(hB H ho).2⟩
  have h : Scale (decode w) r N J H:=by
    have hq: (decode w).q=q:=congrArg Prod.fst he
    have hp: (decode w).C=C:=congrArg Prod.snd he
    exact ⟨by rwa [hp,hq],hw.bound.2.1,ha,by rw [hp];exact hh',hw.bound.2.2.1⟩
  exact no_circuit h hw hc
end Wing
structure Floor (f:Coeff) (u v:Site) : Prop where
  bed:Bed f u
  shell':v∈shell f u
  low:IsMinOn (fun w:Site=>w.2.1) (shell f u) v
  free:circuit (F v) → u.2.2.1<v.2.2.1

theorem floor (h:Bed f u):∃ a b,Floor f a b:=by
  obtain ⟨z,hz⟩:=h.entry
  let N:=max 3 z.2.1
  have hn:2<N:=lt_of_lt_of_le (by norm_num) (le_max_left ..)
  have hp:=h.upper (subset_closure hz)
  obtain ⟨E,hE⟩:=Wing.uniform (q:=z.1.1) (C:=z.1.2) hp.2.2.1 (h.fixed.other hz.1).1 hp.2.1 hn
  let w:Site:=(z.1,z.2.1,min E z.2.2.1,z.2.2.2)
  have hr:z∈room f w:=⟨rfl,min_le_right ..,hz.2.2⟩
  have hk:Bed f w:=⟨h.fixed.other hz.1,⟨_,hr⟩,h.two⟩
  obtain ⟨v,hv,hm⟩:=hk.compact.exists_isMinOn hk.present
    (show ContinuousOn (fun v:Site=>v.2.1) _ from continuous_snd.fst.continuousOn)
  refine ⟨w,v,hk,hv,hm,fun hh=>(min_le_left ..).trans_lt ?_⟩
  exact hE v (hk.skeleton hv).1.symm (hk.well hv) ((hm (subset_closure hr)).trans (le_max_right ..)) hh

theorem Floor.contradiction {d:Site} {a:Site→Plane} {x l r:ℝ} {S:Set Site}
    (h:Floor f u v) (hk:Spread f u a v x) (hx:x∈Ioo l r) (hb:Burst a v l r)
    (hi:circuit (F v) ∨ 0≤d.2.2.1) (hf:d.1=0) (hl:d.2.1<0) (ht:SidePush f u a v x S d)
    (hd:Opens a v d x l r) (he:Frees v d):False:=by
  have hp:=hk.route h.bed h.shell' ht hx hb hd he
  let g(t:ℝ):=v+t • d
  have hs : Tendsto g (𝓝[>] 0) (𝓝 v):=by
    have hh : Continuous g:=by unfold g;fun_prop
    simpa [g] using (hh.tendsto 0).mono_left nhdsWithin_le_nhds
  have hq:Tendsto (fun t:ℝ=>(v,t)) (𝓝[>] 0) (𝓝 (v,0)):=tendsto_const_nhds.prodMk_nhds
    (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hu:∀ᶠ t in 𝓝[>] (0:ℝ),u.2.2.1≤(g t).2.2.1:=by
    rcases hi with hi|hi
    · exact (hs.eventually (continuousAt_snd.snd.fst.eventually_const_lt (h.free hi))).mono fun _ hh=>hh.le
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact (h.bed.skeleton h.shell').2.1.trans (le_add_of_nonneg_right (mul_nonneg ht.le hi))
  have hj:∀ᶠ t in 𝓝[>] (0:ℝ),g t∈room f u ∧ (g t).2.1<v.2.1:=by
    filter_upwards [eventually_mem_nhdsWithin,hp,hs.eventually (hk.frame.regular_near hk.strong),
      hq.eventually he,hu]
      with t ht hj hs he hg
    have ho:Wet (g t):=he (h.bed.damp h.shell') ht
    have hw:¬circuit (F (g t)):=fun he=>no_event hj.target_mem (.inr (.inr (.inr he)))
    have hh:(g t).1=v.1:=by simp [g,hf]
    refine ⟨⟨(h.bed.skeleton h.shell').1.trans hh.symm,hg,(hs ho hw).place,hj⟩,?_⟩
    exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht hl)
  obtain ⟨t,ht,hh⟩:=hj.exists
  exact hh.not_ge (h.low (subset_closure ht))

end Chambers.Sct.Jump.Shoal
