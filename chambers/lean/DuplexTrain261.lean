import DuplexPulse261

/-! Uniform first variation in the two monotone coordinates
near a possible neutral ray. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Port
open FourCycles (Params)
open Ascend (vertex base fit gapD bias)
open Ascend.Motion (col col_reg)
open Two (σ model)
variable {p : Params} {t : ℝ}

theorem advance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : E × ℝ → ℝ} {z : E} (h : AnalyticAt ℝ D (z,t))
    (hd : 0<deriv (fun s => D (z,s)) t) :
    ∀ᶠ w in 𝓝 (z,t),w.2<t → D w<D (w.1,t) := by
  have hw (u : E) (v : ℝ) (ha : AnalyticAt ℝ D (u,v)) :
      HasDerivAt (fun s => D (u,s)) (col D (0,1) (u,v)) v :=
    ha.differentiableAt.hasFDerivAt.comp_hasDerivAt v ((hasDerivAt_const _ u).prodMk (hasDerivAt_id' _))
  rw [(hw _ _ h).deriv] at hd
  obtain ⟨A,hA,B,hB,hv⟩ := mem_nhds_prod_iff.mp
    (h.eventually_analyticAt.and ((col_reg h _).continuousAt.eventually_mem (Ioi_mem_nhds hd)))
  obtain ⟨a,b,ht,h₁⟩ := mem_nhds_iff_exists_Ioo_subset.mp hB
  filter_upwards [continuousAt_fst.eventually hA,continuousAt_snd.eventually (Ioi_mem_nhds ht.1)] with w hu hs hst
  have hh (v : ℝ) (he : v∈Icc w.2 t) := hv (show (w.1,v)∈A ×ˢ B from
    ⟨hu,h₁ ⟨hs.trans_le he.1,he.2.trans_lt ht.2⟩⟩)
  obtain ⟨v,hv,he⟩ := Two.Crest.mean (fun y hy => hw _ _ (hh y hy).1) le_rfl le_rfl hst
  exact sub_pos.mp (he.symm ▸ mul_pos (sub_pos.mpr hst) (hh _ (Ioo_subset_Icc_self hv)).2)

theorem Alive.negative (h : Alive p) (hn : first (endAt p)<0) : Pulse (endAt p) := by
  have hj := h.route.choose_spec
  have he := hj.wall
  have hc : (1:ℝ)∈closure (Ico 0 1) := by rw [closure_Ico zero_ne_one];exact right_mem_Icc.mpr zero_le_one
  obtain ⟨u,hu,hu'⟩ := mem_closure_iff_seq_limit.mp hc
  choose a ha hb using fun i => h.goes (hu i)
  let v := fun i => (hb i).some
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  have ht : Tendsto u (l:Filter ℕ) (𝓝 1) := hu'.mono_left (Ultrafilter.of_le _)
  obtain ⟨g⟩ := guide (p:=p) (t:=1) hj.bay he.focus.zero he.bay.A he.focus.positive
  obtain ⟨hv,hm⟩ := g.near ht ha
  apply he.survival hn (((smooth p).tendsto 1).comp ht) hm ha v
  intro r hr hx
  have hh := advance (g.reg hr.1) (g.push hj.bay hj.front hr)
  filter_upwards [(hx.prodMk_nhds ht).eventually hh,hv] with i hi hj
  have hh := hi (hu i).2
  change g.a (u i)=a i at hj
  simp only [Guide.D,hj,g.anchor] at hh
  exact (sub_eq_zero.mpr (v i).left.fix).symm.trans_lt hh

def offset (v : Ascend.Base) (s : ℝ) : Ascend.Base := (v.1,v.2.1,v.2.2+s)
@[simp] theorem off_zero (v : Ascend.Base) : offset v 0=v := by simp [offset]

def Forward (p : Params) (d : Ascend.Base) := ∀x,Two.Touch p (vertex p) x →
  ∀a : Ascend.Base → Plane,a (base p)=vertex p → AnalyticAt ℝ a (base p) →
    0<col (gapD p a) (0,d) (x,base p)

theorem Wall.progress (h : Wall p) (hn : Port.first p<0) {f : ℝ → Ascend.Base} {d : Ascend.Base}
    (ha : f t=base p) (hs : AnalyticAt ℝ f t) (hf : HasDerivAt f d t) (hd : Forward p d)
    (hh : (t,0)∈closure {v : Plane | v.1<t ∧ v.2<0 ∧ Alive (fit p (offset (f v.1) v.2))}) :
    Pulse p := by
  obtain ⟨u,hu,hu'⟩ := mem_closure_iff_seq_limit.mp hh
  let l := Ultrafilter.of (atTop:Filter ℕ)
  have ht := hu'.mono_left (Ultrafilter.of_le (atTop:Filter ℕ))
  let b (i : ℕ) := offset (f (u i).1) (u i).2
  have hb : Tendsto b l (𝓝 (base p)) := by
    have hc : Continuous (fun z : Ascend.Base × ℝ => offset z.1 z.2) := by unfold offset;fun_prop
    simpa only [off_zero,ha,Function.comp_def] using hc.continuousAt.tendsto.comp
      ((hs.continuousAt.tendsto.comp ht.fst_nhds).prodMk_nhds ht.snd_nhds)
  choose m hm hv using fun i => (hu i).2.2
  let v := fun i => (hv i).some
  obtain ⟨a,he,hr,hz,_⟩ := Ascend.branch (p:=p) (v:=base p) (b:=vertex p) h.bay.range.2.2.2 h.bay.A h.focus.zero h.focus.positive
  have hr' : a ∘ b =ᶠ[l] m := by
    filter_upwards [hb.eventually hz,hb.eventually (hr.continuousAt.snd.eventually_mem
      (Ioi_mem_nhds (he.symm ▸ h.outline.high)))] with i hi hi'
    exact (hm i).only _ hi hi'
  have hv' := (hr.continuousAt.tendsto.comp hb).congr' hr'
  rw [he] at hv'
  apply h.survival (q:=fun i => fit p (b i)) (l:=l) hn ((Ascend.fit_cont p).continuousAt.tendsto.comp hb) hv' hm v
  intro x hx hx'
  let D := gapD p a
  have hD : AnalyticAt ℝ D (x,base p) :=
    (Ascend.regular_ray (Ascend.fit_reg p).contDiffAt.analyticAt hr
      (by simpa [he] using hx.1.ray) (by simpa [he] using hx.1.zero)).1
  let F (z : Plane) := (z.1,f z.2)
  have hF : AnalyticAt ℝ (D ∘ F) (x,t) := by
    rw [←ha] at hD
    exact hD.comp (f:=F) (x:=(x,t)) (analyticAt_fst.prod (hs.comp (f:=Prod.snd) (x:=(x,t)) analyticAt_snd))
  have h₁ := (hD.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq t
    ((hasDerivAt_const t x).prodMk hf) (by rw [ha])).deriv
  have hinc := advance hF (show 0<deriv (D ∘ (fun s => (x,f s))) t by rw [h₁];exact hd _ hx a he hr)
  let G (z : Ascend.Point × ℝ) := (z.1.1,offset z.1.2 z.2)
  have hG : AnalyticAt ℝ (D ∘ G) ((x,base p),0) := by
    have heq : G ((x,base p),0)=(x,base p) := by simp [G]
    rw [←heq] at hD
    apply hD.comp (f:=G)
    apply ContDiffAt.analyticAt;unfold G offset;fun_prop
  have h₂ : HasDerivAt (fun s => (x,offset (base p) s)) bias 0 :=
    (hasDerivAt_const 0 x).prodMk ((hasDerivAt_const 0 p.A).prodMk
      ((hasDerivAt_const 0 p.e).prodMk ((hasDerivAt_id' 0).const_add p.j)))
  have h₃ := (hD.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 h₂ (by rw [off_zero])).deriv
  have hj := advance hG (show 0<deriv (D ∘ (fun s => (x,offset (base p) s))) 0 by
    rw [h₃];exact Ratio.bias h.bay he hr hx)
  have he' := hs.continuousAt.tendsto.comp ht.fst_nhds
  rw [ha] at he'
  filter_upwards [(hx'.prodMk_nhds ht.fst_nhds).eventually hinc,
    ((hx'.prodMk_nhds he').prodMk_nhds ht.snd_nhds).eventually hj,hr'] with i hi hi' he''
  have h₄ := hi (hu i).1
  have h₅ := hi' (hu i).2.1
  simp only [Function.comp_apply,G,off_zero] at h₅
  have hh := h₅.trans h₄
  change σ (fit p (b i)) (a (b i)) (v i).lo < σ (fit p (f t)) (a (f t)) (v i).lo at hh
  change a (b i)=m i at he''
  rw [he'',ha,he,Ascend.original] at hh
  exact (sub_eq_zero.mpr (v i).left.fix).symm.trans_lt hh
end Chambers.Fence.Port