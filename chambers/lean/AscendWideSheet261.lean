import AscendWideGeometry261
import AscendSigns261

/-! Motion into the higher source nest at an order-two
contact in the mixed chart. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles One.Stable Confinement
open Bautin (model)
variable {p : Params} {m : Plane} {x R : ℝ}

theorem Span.wide_lift (s : Span p m x R) (hp : LargerSide p)
    (he : p.field.eval m=0) (hy : 0<m.2) (ht : p.field.trace m=0) (hd : 0<p.field.det m)
    (hn : Hopf.first (model p) m<0) {V : Set (Coeff × Plane)} (hv : V∈𝓝 (model p,m)) :
    ∃ j a, (model (fit p (p.A,p.e,j)),a)∈V ∧ Nonempty (Stack (fit p (p.A,p.e,j)) a) := by
  have hd' : 0<det (model p) m := by rw [←field_det,model_field];exact hd
  have hz' : vel (model p) m=0 := (evalu _ _).symm.trans he
  obtain ⟨L,hL,hl⟩ := negative_test hz' ((trace _ _).symm.trans ht) hd' hn (s.ray x ⟨le_rfl,s.lt.le⟩).pos
  obtain ⟨a,ha,hs,he',_⟩ := branch (p:=p) (v:=base p) hp.hp.2.2.2 hy he hd
  have hmark : (fit p (base p)).field.eval (a (base p))=0 := by simpa [ha]
  have hspan : Span (fit p (base p)) (a (base p)) x R := by simpa [ha]
  have hr (r : ℝ) (hr : r∈Icc L R) : HasRay (fit p (base p)).field (a (base p)) r := by
    rw [original,ha];exact s.under he hy r ⟨hL.1.trans_le hr.1,hr.2⟩
  have hneg := fixed_ray hs (hr _ ⟨le_rfl,(hL.2.trans s.lt).le⟩) hmark
  have hcont := (fit_cont p).continuousAt.prodMk hs.continuousAt
  have hm : V∈𝓝 (model (fit p (base p)),a (base p)) := by simpa [ha]
  have test : ∀ᶠ u in 𝓝 (base p), 0<height p u → (model (fit p u),a u)∈V ∧
      Nonempty (Stack (fit p u) (a u)) := by
    filter_upwards [hspan.keep hs hmark,fixed_band hs hr hmark,
      hneg.eventually_mem (Iio_mem_nhds (show Confinement.delta (fit p (base p)).field (a (base p)) L<0 by simpa [ha])),
      he',hs.continuousAt.snd.eventually_mem (Ioi_mem_nhds (show 0<(a (base p)).2 by rwa [ha])),
      continuousAt_fst.eventually_mem (Ioi_mem_nhds (show 0<(base p).1 from hp.pos)),hcont.eventually_mem hm]
      with u hspan hh hl he hy hA hu ht
    exact ⟨hu,wide_pulse (larger_fit hp hA) he hy ht ⟨hL.2,s.lt⟩ hh hl hspan.inner hspan.outer⟩
  have hc : ContinuousAt (fun j : ℝ => (p.A,p.e,j)) p.j := by fun_prop
  obtain ⟨j,hj,hh⟩ := (eventually_mem_nhdsWithin.and
    ((hc.eventually test).filter_mono (show 𝓝[>] p.j≤𝓝 p.j from nhdsWithin_le_nhds))).exists
  have hg := (wide_vertex hp he hy ht).2
  rw [Params.α,height_eq hp.hp,div_eq_zero_iff] at hg
  have hg := hg.resolve_right (add_pos zero_lt_one hp.pos).ne'
  refine ⟨j,_,hh ?_⟩
  change p.j<j at hj
  dsimp only [height,base] at hg ⊢
  linarith

theorem Focused.wide_sheet (h : Focused p) (hp : LargerSide p) :
    ∀ᶠ w in 𝓝 (p.A,p.e), LargerSide (sheet p w) ∧ Focused (sheet p w) := by
  have he : liftSheet p (p.A,p.e)=base p := by simp [liftSheet,h.ceiling_eq,base]
  have hv : ContinuousAt (fun v => (fit p v).field.det (vertex (fit p v))) (base p) := by
    simp only [fit,Params.field,FourCycles.Field.det,FourCycles.Poly.dx,FourCycles.Poly.dy,vertex,Params.t]
    fun_prop
  have hnear := (lift_continuous p).tendsto (p.A,p.e)
  rw [he] at hnear
  filter_upwards [continuousAt_fst.eventually_mem (Ioi_mem_nhds hp.pos),
    hnear.eventually (hv.eventually_mem (Ioi_mem_nhds h.positive)),
    hnear.eventually ((beta_cont p (base p) hp.pos).eventually_mem (Ioi_mem_nhds h.amplitude))]
    with w hA hd hb
  have ha : LargerSide (sheet p w) := larger_fit hp hA
  have hα : (sheet p w).α=0 := by
    rw [Params.α,height_eq ha.hp]
    change -(ceiling p w.1 w.2-ceiling p w.1 w.2)/_=0
    simp
  exact ⟨ha,⟨ha.hp,h.q,h.k,hα,h.scale,hb⟩,hd⟩

theorem Focused.wide_move (h : Focused p) (hp : LargerSide p) (hf : Hopf.first (model p) (vertex p)=0)
    {P : Base → Prop} (hP : ∀ᶠ v in 𝓝 (base p), P v) :
    ∃ v, p.A<v.1 ∧ p.e<v.2.1 ∧ LargerSide (fit p v) ∧ Focused (fit p v) ∧
      Hopf.first (model (fit p v)) (vertex (fit p v))<0 ∧ P v := by
  have he : liftSheet p (p.A,p.e)=base p := by simp [liftSheet,h.ceiling_eq,base]
  rw [←he] at hP
  obtain ⟨A,hA,B,hB,hU⟩ := mem_nhds_prod_iff.mp ((h.wide_sheet hp).and
    ((lift_continuous p).continuousAt.eventually hP))
  obtain ⟨e,he,hb⟩ := (eventually_mem_nhdsWithin.and
    (show ∀ᶠ x in 𝓝[>] p.e, x∈B from nhdsWithin_le_nhds hB)).exists
  have hs := h.bias_neg hf he
  have hc : ContinuousAt (fun a => score (sheet p (a,e))) p.A :=
    ((score_cont p (liftSheet p (p.A,e)) hp.pos).comp (lift_continuous p).continuousAt).comp
      (f:=fun a : ℝ => (a,e)) (x:=p.A) (continuousAt_id.prodMk continuousAt_const)
  obtain ⟨a,ha,hb',hh⟩ := (eventually_mem_nhdsWithin.and
    ((show ∀ᶠ x in 𝓝[>] p.A, x∈A from nhdsWithin_le_nhds hA).and
      ((hc.eventually_mem (Iio_mem_nhds hs)).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨⟨h₀,h₁⟩,h₂⟩ := hU (show (a,e)∈A ×ˢ B from ⟨hb',hb⟩)
  have hi := h₁.first.symm ▸ mul_neg_of_pos_of_neg h₀.pos hh
  exact ⟨liftSheet p (a,e),ha,he,h₀,h₁,neg_of_mul_neg_right hi (pow_nonneg h₁.pos.le _),h₂⟩

theorem Focused.wide_above (h : Focused p) (hp : LargerSide p) (h₁ : Hopf.first (model p) (vertex p)=0)
    (hb : (p.field.nest (vertex p)).Nonempty) {V : Set (Coeff × Plane)} (hV : V∈𝓝 (model p,vertex p)) :
    ∃ v a, p.A<v.1 ∧ p.e<v.2.1 ∧ (model (fit p v),a)∈V ∧ Nonempty (Stack (fit p v) a) := by
  have hc : (hits p.field (vertex p)).Nonempty := by
    by_contra! he
    have hx := nest_hits p (vertex p)
    rw [he,encard_empty,nonpos_iff_eq_zero,encard_eq_zero] at hx
    exact hb.ne_empty hx
  obtain ⟨r,hr,hf⟩ := hc
  obtain ⟨x,R,hspan⟩ := h.signs h₁.ge (show Cross p (vertex p) r from
    ⟨h.zero,h.range.1,hr,sub_eq_zero.mp hf⟩)
  let a := fun w => vertex (fit p w)
  have h₀ : Span (fit p (base p)) (a (base p)) x R := hspan
  have ht : AnalyticAt ℝ a (base p) := vertex_reg p (base p)
  have hc := (fit_cont p).continuousAt.prodMk ht.continuousAt
  have hnear : ∀ᶠ w in 𝓝 (base p), V∈𝓝 (model (fit p w),a w) :=
    hc.eventually (eventually_eventually_nhds.mpr hV)
  obtain ⟨v,ha,he,hu,ht,hn,hs,hv⟩ := h.wide_move hp h₁ ((h₀.keep ht h.zero).and hnear)
  obtain ⟨j,m,hv,hs⟩ := hs.wide_lift hu ht.zero hu.pos ht.weak ht.positive hn hv
  exact ⟨(v.1,v.2.1,j),m,ha,he,hv,hs⟩

end Chambers.Ascend
