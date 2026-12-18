import AscendDuetEnclose261
import AscendDuetClimb261

/-! Exact chamber coverage of the two possible ordered
    2+1 distributions in the three-direction chart. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles (Params)
open Chambers.Affine
open Shelf (Site Approach)
variable {x y : U} {u v w : Site} {c : ℝ}

theorem at_tip (h : Approach y w) (hg : Shelf.grade h.chart=0)
    (hs : Focused.strength h.chart=5) : w=tip h.chart := by
  let p := h.chart
  have ha : p.A=endA p := by
    have hp : 0<p.q := h.range.left
    change (1+2*p.q)*(1+p.A)=5 at hs
    unfold endA
    apply (eq_div_iff (by positivity)).mpr
    linarith only [hs]
  have hh : Place p p.A := ha.symm ▸ end_place h.range h.strength.1
  have he : crest p p.A=p.e := by
    rw [grade_pad hh.lower] at hg
    exact sub_eq_zero.mp ((mul_eq_zero.mp hg).resolve_left (sub_pos.mpr hh.lower).ne')
  change w=tip p
  unfold tip ridge
  rw [←ha,he,sub_zero,←Shelf.grounded h.focused]
  rfl

theorem Mix.maximizer (h : Mix x y v) (he : c*endA (param v)<test (border v) c v)
    (hw : w∈closure (allowed x y v c)) : v.2.1≤w.2.1 ∧
    ∃d : Approach y w,Shelf.grade d.chart<0 ∨ Focused.strength d.chart<5 := by
  obtain ⟨z,hz,hl⟩ := mem_closure_iff_seq_limit.mp hw
  have ht : Shelf.Touch y w := isClosed_closure.mem_of_tendsto hl (Eventually.of_forall fun n=>(hz n).1.2.1)
  have h₁ : w.1=v.1 := tendsto_nhds_unique (continuousAt_fst.tendsto.comp hl)
    (tendsto_const_nhds.congr' (.of_forall fun n=>(hz n).2.1.symm))
  have h₂ : v.2.1≤w.2.1 := ge_of_tendsto ((continuousAt_fst.comp continuousAt_snd).tendsto.comp hl)
    (Eventually.of_forall fun n=>(hz n).2.2.1)
  have h₃ : w.2.2.2=0 := tendsto_nhds_unique
    ((continuousAt_snd.comp (continuousAt_snd.comp continuousAt_snd)).tendsto.comp hl)
    (tendsto_const_nhds.congr' (.of_forall fun n=>(Shelf.grounded (hz n).1.1.2.focus).symm))
  have hp : LargerSide (param w) := by
    have hv := h.2.2.range
    have ha : 0<(param w).A := hv.pos.trans_le h₂
    have hs : (param w).q=(param v).q := congrArg Prod.fst h₁
    have hu : (param w).C=(param v).C := congrArg Prod.snd h₁
    exact ⟨ha,hs.symm ▸ hv.left,hs.symm ▸ hv.right,by simpa only [Params.k,hs,hu] using hv.contrast,
      by simpa only [Params.θ,Params.k,Params.t,hs,hu] using hv.theta⟩
  obtain ⟨d⟩ := ht.approach hp h₃
  have hk : test (border v) c v≤test (border v) c w :=
    ge_of_tendsto ((test_reg (flat_frame d)).continuousAt.tendsto.comp hl)
      (Eventually.of_forall fun n=>(hz n).2.2.2)
  refine ⟨h₂,d,?_⟩
  rcases d.grade_le.lt_or_eq with hg|hg
  · exact .inl hg
  rcases d.frame.size.lt_or_eq with hc|hc
  · exact .inr hc
  rw [(at_tip d hg hc).trans (tip_fixed h₁)] at hk
  have hzero : test (border v) c (tip (param v))=c*endA (param v) := by
    simp only [test,border,sub_self,zero_pow two_ne_zero,zero_add];rfl
  exact (he.not_ge (hk.trans_eq hzero)).elim

theorem Contact.reaches (h : Contact x u) : Reached x := by
  by_contra hn
  obtain ⟨y,hm⟩ := h.mixed hn
  obtain ⟨v,hv,hneq⟩ := hm.adjust
  obtain ⟨c,hc,hb⟩ := small_test hneq
  let S := allowed x y v c
  have hS : v∈S := ⟨hv,rfl,le_rfl,le_rfl⟩
  have hg : Continuous (fun w : Site=>w.2.1) := continuous_fst.comp continuous_snd
  obtain ⟨w,hw,hmax⟩ := enclosed.exists_isMaxOn ⟨_,subset_closure hS⟩ hg.continuousOn
  obtain ⟨ha,d,hd⟩ := hv.maximizer hb hw
  obtain ⟨z,hz,t,ht,he,hgt,hQ⟩ := improvement (b:=border v) d hw (fun _ hh=>hh.1) hn hd hc
  have ht' : t∈S := ⟨ht,he.trans hz.2.1,ha.trans hgt.le,hz.2.2.2.trans hQ.le⟩
  exact hgt.not_ge (hmax (subset_closure ht'))

theorem paired : Paired := fun _ _ h _ _ k => h.reached.reaches.equal k.reached.reaches

theorem three_dual_upper : bins (-1) unequalCounts (3,2)≤1 ∧ bins (-1) unequalCounts (3,1)≤1 :=
  paired.bounds

end Chambers.Ascend.Duets