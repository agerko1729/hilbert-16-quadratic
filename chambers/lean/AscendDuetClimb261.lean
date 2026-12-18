import AscendDuetLit261

/-! On a uniform time interval a compensated comparison
    increases the ordinate and the exclusion test. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open Shelf (Site Approach liftRate balance)
variable {x y : U} {v w : Site} {b c : ℝ} {S : Set Site}

theorem improvement (h : Approach y v) (hv : v∈closure S) (hg : ∀ w∈S,Mix x y w)
    (hn : ¬Reached x) (hh : Shelf.grade h.chart<0 ∨ Focused.strength h.chart<5) (hc : 0<c) :
    ∃w∈S,∃u,Mix x y u ∧ u.1=w.1 ∧ v.2.1<u.2.1 ∧ test b c w<test b c u := by
  let p := h.chart
  let i := p.direction.A
  have hi : 0 < i := Shelf.advance h.range h.room_pos
  have hf := flat_frame h
  have hp := (lit h hv hg hh).and (test_gain (b:=b) hf hc)
  obtain ⟨z,hz,hl,hQ⟩ := (eventually_mem_nhdsWithin.and
    (hp.filter_mono (show 𝓝[<] (balance p)≤𝓝 _ from nhdsWithin_le_nhds))).exists
  obtain ⟨hz,hj⟩ := pressed h hz
  obtain ⟨r,K,hK,hS,hP⟩ := hl
  let G := fun w : (Site × ℝ) × ℝ => Shelf.glide i z w.1.1 w.2
  have ha : AnalyticAt ℝ G ((v,r),0) := analyticAt_fst.comp (Shelf.slide_reg (r:=r) h i z)
  have h₀ : G ((v,r),0)=v := Shelf.same _ _ _
  have hs : ∀ᶠw in 𝓝 ((v,r),(0:ℝ)),w.1∈K → ContinuousAt G w ∧ Flat (param (G w)) ∧
      (0<w.2 → Maintains (Shelf.glide i z w.1.1) w.2 ∧ Signal (G w) ∧ test b c w.1.1<test b c (G w)) := by
    have ht := ha.continuousAt.tendsto
    rw [h₀] at ht
    have he : ContinuousAt (fun w : (Site × ℝ) × ℝ => (w.1.1,w.2)) ((v,r),0) := by fun_prop
    filter_upwards [ha.eventually_analyticAt,ht.eventually hf.near,ht.eventually hj,hP,he.eventually hQ]
      with w ha hf hj hP hQ hw
    have hm := hg _ (hS w.1 hw)
    have hf := hf (Shelf.grounded (v:=w.1.1) hm.1.2.focus)
    exact ⟨ha.continuousAt,hf,fun t => ⟨sliding hf hz hj,hP hw t hf.focus,hQ t⟩⟩
  obtain ⟨T,hT,hstage⟩ := Motion.duration hs
  have hT' : T∈Icc 0 T := ⟨hT.le,le_rfl⟩
  have hcomp : Continuous (fun u : Site × ℝ=>u.1.2.1+i*T) := by fun_prop
  have ht : v.2.1<v.2.1+i*T := lt_add_of_pos_right _ (mul_pos hi hT)
  obtain ⟨w,⟨hw,hu⟩,hk⟩ := mem_closure_iff_nhds.mp hK _
    (hstage.and (hcomp.continuousAt.eventually_mem (Ioi_mem_nhds ht)))
  let g := Shelf.glide i z w.1
  have hm : Mix x y (g 0) := by rw [show g 0=w.1 from Shelf.same _ _ _];exact hg _ (hS w hk)
  have hd : ∀t∈Icc 0 T, ContinuousAt g t := by
    intro t ht
    exact (hw t ht hk).1.comp (continuousAt_const.prodMk continuousAt_id)
  refine ⟨w.1,hS w hk,g T,hm.keeps hn hd ?_ T hT',rfl,hu,((hw T hT' hk).2.2 hT).2.2⟩
  apply follow hm.1 hd (fun _ _=>rfl) (fun t ht=>(hw t ht hk).2.1)
  intro t ht
  have h₁ := (hw _ (Ioc_subset_Icc_self ht) hk).2.2 ht.1
  exact ⟨h₁.1,h₁.2.1⟩

end Chambers.Ascend.Duets