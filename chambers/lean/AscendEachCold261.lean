import AscendEachSign261
import AscendEachBend261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles Confinement One.Stable Motion
open Bautin (model)
open Bautin.Sky (Pure Flight)
variable {p : Params} {x : U} {a : Base → Plane} {m : Plane} {s r : ℝ}

open Curve
theorem Strong.unique (h : Strong p) (hs : Cross p m s) (hr : Cross p m r) : s=r := by
  obtain ⟨n,hn⟩ := h.data
  have he := (pure_well h.toLargerSide h.pure hs.zero hs.pos).unique _ hn.high hn.zero
  subst n
  exact only hn hs hr

theorem Minimal.arc (h : Minimal x p) (k : Mark p a) (hr : unitAt p (a (base p)) r)
    (ht : 0<p.R p.A) {ε : ℝ} (he : 0<ε) :
    ∃l u,r∈Ioo l u ∧ u-l<ε ∧ ∀ᶠv in 𝓝 (base p),Conv (liftZ p a) v l u ∧
      Duets.Span (fit p v) (a v) l u ∧ (Strong (fit p v) → ∀s,Cross (fit p v) (a v) s → s∈Ioo l u) := by
  let G := liftZ p a
  have hh : AnalyticAt ℝ G (r,base p) := (k.reg hr.1).neg
  have ht' : 0<R (bend G) (r,base p) := by
    rw [←R_eq hh]
    change 0 < iteratedDeriv 3 (-(D p (a (base p)))) r
    rw [iteratedDeriv_neg]
    exact neg_pos.mpr (h.third k hr ht)
  have hm := R_reg (R_reg (R_reg hh))
  obtain ⟨V,hV,W,hW,hg⟩ := mem_nhds_prod_iff.mp (hh.eventually_analyticAt.and
    (hm.continuousAt.eventually_const_lt ht'))
  obtain ⟨L,U,hU,hz⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hV (h.sign_change k hr ht))
  obtain ⟨l,hl,h₁⟩ := exists_between (max_lt hU.1 (show r-ε/3<r by linarith only [he]))
  obtain ⟨u,h₂,hu⟩ := exists_between (lt_min hU.2 (show r<r+ε/3 by linarith only [he]))
  have hspan {s : ℝ} (hs : s∈Icc l u) : s∈Ioo L U :=
    ⟨((le_max_left ..).trans_lt hl).trans_le hs.1,hs.2.trans_lt (hu.trans_le (min_le_left ..))⟩
  have hv : Duets.Span p (a (base p)) l u := fun _ hs=>(hz (hspan hs)).2.1
  have ha := (hz (hspan ⟨le_rfl,(h₁.trans h₂).le⟩)).2
  have hb := (hz (hspan ⟨(h₁.trans h₂).le,le_rfl⟩)).2
  refine ⟨l,u,⟨h₁,h₂⟩,by linarith only [le_max_right L (r-ε/3),min_le_right U (r+ε/3),he,hl,hu],?_⟩
  filter_upwards [hW,k.span hv,(k.value ha.1).eventually_mem (Ioi_mem_nhds (ha.2.1 h₁)),
    (k.value hb.1).eventually_mem (Iio_mem_nhds (hb.2.2 h₂))] with v hw hs hl hu
  refine ⟨fun y hy=>hg (show (y,v)∈V×ˢ W from ⟨(hz (hspan (Ioo_subset_Icc_self hy))).1,hw⟩),hs,?_⟩
  intro hi y hy
  obtain ⟨s,hx,he⟩ := intermediate_value_Icc' (h₁.trans h₂).le (span_cont hy.zero hs) ⟨hu.le,hl.le⟩
  have hv := hi.unique hy ⟨hy.zero,hy.pos,hs _ hx,sub_eq_zero.mp he⟩
  subst y
  exact ⟨hx.1.lt_of_ne (fun e=>hl.ne' (e ▸ he)), hx.2.lt_of_ne (fun e=>hu.ne (e ▸ he))⟩

theorem Minimal.cold (h : Minimal x p) : p.R p.A=0 := by
  rcases h.alert.close.top.eq_or_lt with hr|hr
  · exact hr.symm
  exfalso
  obtain ⟨a,k⟩ := h.alert.mark
  obtain ⟨r,hh⟩ := h.alert.positive k hr
  obtain ⟨σ,hs,hK⟩ := Curve.sign h.alert k
  obtain ⟨d,hd,hv⟩ := choose h.alert hr k hh (σ:= -σ) (by rcases hs with rfl|rfl <;> simp)
  apply h.hot_exit k hh hr hK (fun _ h=>h.1) hd
  let G := liftZ p a
  have he := k.reg hh.1
  have hj : σ*col G (0,d) (r,base p)<0 := by
    unfold G liftZ col
    rw [he.differentiableAt.hasFDerivAt.neg.fderiv]
    simpa [col] using hv
  obtain ⟨ε,hε,hg⟩ := testing he.neg hj
  obtain ⟨l,u,hi,hl,hw⟩ := h.arc k hh hr hε
  let o := ((d,(base p,(0:ℝ))),r)
  have hp : ContinuousAt guidePoint o := by unfold guidePoint L;fun_prop
  have hm : Tendsto guidePoint (𝓝 o) (𝓝 (r,base p)) := by simpa only [guidePoint,o,L₀] using hp.tendsto
  have hb : ContinuousAt (fun z : (Base × (Base × ℝ)) × ℝ=>z.1.2.1) o := by fun_prop
  filter_upwards [hg,hb.eventually hw,hm.eventually he.eventually_analyticAt,continuousAt_snd.eventually_mem
    (Ioo_mem_nhds hi.1 hi.2)] with z hg hm he hy hσ ht hn
  obtain ⟨hu,s,hs',hs''⟩ := hσ
  obtain ⟨h₁,h₂⟩ := hg ht
  have hz : G (guidePoint z)=0 := neg_eq_zero.mpr (sub_eq_zero.mpr hn.1.fix)
  have hd : R G (guidePoint z)=0 := by
    unfold Curve.R G liftZ
    rw [he.differentiableAt.hasFDerivAt.neg.fderiv]
    exact neg_eq_zero.mpr ((radial he.differentiableAt).symm.trans hn.2)
  change Curve.test G σ ε (guidePoint z)<Curve.test G σ ε _ at h₁
  change Curve.test G σ 0 (guidePoint z)<Curve.test G σ 0 _ at h₂
  simp only [Curve.test,hz,hd,mul_zero,zero_mul,sub_zero,sub_pos] at h₁ h₂
  exact h₁.not_ge (brace hm.1 hu.1 hm.2.1 (hm.2.2 hu.1 s hs') hy hs' hl hs hs'' h₂)

end Chambers.Ascend.Duets.OneEach
