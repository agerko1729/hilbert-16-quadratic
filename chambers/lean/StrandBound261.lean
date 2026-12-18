import StrandRamp261

/-! Uniform lower bound on e at a loop,
    for bounded A and fixed q and C. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Wire
open FourCycles
namespace Wing
variable {r N J H y b:ℝ} {v:Site} {m:Plane}
theorem Scale.excludes (h:Scale (decode v) r N J H) (hw:Well (decode v))
    (hc:Crest v m) (s:Rail v m (-1) b):False:=by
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
  let P:=wall (decode v) r H ∘ z
  have hi:P 0≤0:=by simp only [P,comp_apply,z,neg_zero,s.start];exact (h.bottom s.pos s.small).le
  have he:P (-t)<0:=Barriers.fence (fun u hu=>along (hd u hu) (hm u hu).1) hi
    (fun u hu=>h.down (hm u hu).1 (hm u hu).2) _ ⟨neg_pos.mpr ht,le_rfl⟩
  have hf:=s.down t ht
  rw [scaled,neg_one_smul] at hf
  have hfin:=h.finish (w:=s.z t) hy (neg_neg_iff_pos.mp hf)
  simp only [P,comp_apply,z,neg_neg] at he
  exact hfin.not_gt he
theorem Scale.no_circuit (h:Scale (decode v) r N J H) (hw:Well (decode v)) :¬circuit (F v):=by
  intro he
  obtain ⟨m,hk,hh⟩:=hw.curl he
  obtain ⟨z⟩:=hk.curve hw hh
  have hp:ChamberSingleLoop.Profile (decode v):=⟨hw.mode.2.2.1,hw.bound.1.2.1,hw.bound.2.1,hw.mode.2.1,hw.bound.2.2.1⟩
  obtain ⟨c,_,he,_⟩:=z.retime (ChamberSingleLoop.region hp z)
  exact h.excludes hw hk (Rail.of_knot c hk hw he (by norm_num)).some
theorem uniform {q C N:ℝ} (hq:0<q) (hu:q<1/3) (hp:0<C) (hn:2<N):
    ∃ E:ℝ,∀ w:Site,w.1=(q,C) → Well (decode w) → w.2.1≤N → circuit (F w) → E<w.2.2.1:=by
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
  exact h.no_circuit hw hc
end Wing
end Chambers.Sct.Jump.Wire