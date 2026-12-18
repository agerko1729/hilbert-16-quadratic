import AscendEachOut261

/-! Positive exterior displacement is impossible at a weak
    mark within the cofactor band. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles (Params)
open Bautin (model)
open Bautin.Sky (Pure res off dip g)
variable {p : Params} {m : Plane} {b : FourCycles.Positive.Profile}

theorem heated (h : Well p m) (hh : 0<height p (base p)) : 0<p.field.trace m := by
  have he := (h.sign_R h.region.pos).1.mp ((height_eq h.region.hp).trans_gt hh)
  rw [Params.mark_trace h.region.hp h.upper h.zero,Params.h]
  exact div_pos (mul_pos (sub_pos.mpr he) (by linarith only [h.upper])) h.upper

theorem Outward.conflict (h : Outward p m) (k : Well p m) {T : ℝ} (ht : 0<T)
    (hv : Stem p m T) (hu : Free p m T) (hd : D p m T<0) : False := by
  obtain ⟨R,hr,hs,hf,hp⟩ := h
  rcases le_total T R with he|he
  · obtain ⟨y,hy,h₀⟩ := intermediate_value_Icc he (span_cont k.zero (hs.part ht)) ⟨hd.le,hp.le⟩
    exact (hu _ ⟨k.zero,k.upper,hs.part ht _ hy,sub_eq_zero.mp h₀⟩).not_ge hy.1
  obtain ⟨y,hy,h₀⟩ := intermediate_value_Icc' he (span_cont k.zero (hv.part hr)) ⟨hd.le,hp.le⟩
  exact (hf _ ⟨k.zero,k.upper,hv.part hr _ hy,sub_eq_zero.mp h₀⟩).not_ge hy.1

theorem warm_near (h : Banks p b m) (ht : height p (base p)=0) :
    (base p,m)∈closure {z : Base × Plane | Band (fit p z.1) ∧ Well (fit p z.1) z.2 ∧
      Pure (model (fit p z.1)) ∧ 0<(fit p z.1).β ∧ 0<height p z.1} := by
  let s := 2/p.A
  have hc := decrease_zero (advance_cap (p:=p) s) (by norm_num)
  have hd : -(p.A*s-1)<0 := by unfold s;field_simp [h.region.pos.ne'];norm_num
  have hv := decrease_zero (advance_height (p:=p) s).fun_neg hd
  obtain ⟨a,h₀,ha,he,_⟩ := branch (p:=p) (v:=base p) h.region.hp.2.2.2 h.upper h.zero h.positive
  let k := advance p s
  have hk : Tendsto k (𝓝[>] 0) (𝓝 (base p)) := by
    simpa [k] using (advance_deriv p s).continuousAt.tendsto.mono_left
      (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  have hm := ha.continuousAt.tendsto.comp hk
  rw [h₀] at hm
  have hl : Continuous (fun w : Base => res (fit p w) (angle p 0) 0) := by
    simp only [res,dip,off,g,fit,Params.k];fun_prop
  have hB : ContinuousAt (fun w : Base => (fit p w).β) (base p) := by
    have hp : 1+p.A≠0 := by linarith [h.region.pos]
    simp only [Params.β,Params.R,Params.xNull,fit]
    fun_prop (disch := simp [base,hp,h.region.hp.2.2.2])
  apply mem_closure_of_tendsto (hk.prodMk_nhds hm)
  filter_upwards [hc,hv,hk.eventually he,hm.snd_nhds.eventually (Ioi_mem_nhds h.upper),
    (hl.continuousAt.tendsto.comp hk).eventually (Ioi_mem_nhds h.band.low),
    (hB.tendsto.comp hk).eventually (Ioi_mem_nhds h.cold.beta),
    hk.fst_nhds.eventually (Ioi_mem_nhds h.region.pos),
    ((fit_cont p).continuousAt.tendsto.comp hk).eventually (Shelf.pure_near h.pure h.region.infinity)]
    with t hc hv he hm hl hB hi hp
  rw [advance_zero] at hc
  rw [advance_zero,ht] at hv
  let w := larger_fit h.region hi
  exact ⟨⟨w,hl,hc.le.trans h.band.high⟩,pure_well w hp he hm,hp,hB,neg_lt_neg_iff.mp hv⟩

theorem no_outward (h : Banks p b m) (ht : p.R p.A=0) (ho : Outward p m) : False := by
  obtain ⟨rfl,hf⟩ := h.focus ht
  have hv := warm_near h ((height_eq h.region.hp).symm.trans ht)
  rcases lt_or_ge (score p) 0 with hn|hg
  · have h₁ := (Shelf.grade_neg hf).mp ((Shelf.grade_eq hf).trans_lt hn)
    have he := ho.persists h.still (fun R hR _=>negative_test ((evalu _ _).symm.trans hf.zero)
      ((trace _ _).symm.trans hf.weak) ((determinant _ _).symm.trans_gt hf.positive) h₁ hR)
    obtain ⟨z,hz,w,u,hp,hb,ht⟩ := mem_closure_iff_nhds.mp hv _ he
    obtain ⟨⟨R,_,hs,hu,hd⟩,x,hx⟩ := hz u.zero u.upper
    obtain ⟨c,hc⟩ := born w hb.le u.zero u.upper ht (hu _ hx) (hs.part hx.ray.pos)
      (sub_eq_zero.mpr hx.fix).le hd hu
    exact no_bare hc
  obtain ⟨hi,f,hf',he,hj⟩ := initial h.band hf h.cold.repr hg
  obtain ⟨R,hr,hs,hu,hd⟩ := ho
  have hw := inward_near h.band hf' hi he hj
  have hP := ((hs.part hr).near h.zero).1 R ⟨le_rfl,le_rfl⟩
  obtain ⟨z,⟨hz,hr',hu',hd'⟩,w,u,hp,hb,ht⟩ := mem_closure_iff_nhds.mp hv _
    (hw.and ((hs.weak h.toWell hf.weak).and ((h.still.cut hr hu).and (hP.eventually_mem (Ioi_mem_nhds hd)))))
  have he := hz w
  have ho : Outward (fit p z.1) z.2 := ⟨R,hr,hr' u.zero,hu',hd'⟩
  obtain ⟨T,hT,hv,hu,hd⟩ := trapped_source u (heated u ht) hp (s:=angle p f) (angled h.region hf').1 he.1 he.2
  exact ho.conflict u hT hv hu hd

end Chambers.Ascend.Duets.OneEach