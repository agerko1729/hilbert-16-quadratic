import AscendBasinScale261

/-! Compactness bounds in the full chart, including
variable angular parameters. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles (Params)
open Bautin (model)
abbrev Patch := (ℝ × ℝ) × Base
def code (p : Params) : Patch := ((p.q,p.C),base p)
def form (z : Patch) : Params := ⟨z.1.1,z.1.2,z.2.1,z.2.2.1,z.2.2.2⟩
@[simp] theorem code_form (z : Patch) : code (form z)=z := rfl
@[simp] theorem form_code (p : Params) : form (code p)=p := rfl
variable {p : Params} {v : Patch}

theorem model_cont (h : Index (form v)) : ContinuousAt (fun z => model (form z)) v := by
  have hv : 1+2*v.1.1≠0 := h.bank.ne'
  apply continuousAt_pi.mpr
  intro i
  fin_cases i <;> simp [model,form] <;> fun_prop

theorem theta_cont (h : Index (form v)) : ContinuousAt (fun z => (form z).θ) v := by
  have hv : 1+2*v.1.1≠0 := h.bank.ne'
  have hu : 1-v.1.1≠0 := h.k_pos.ne'
  simp only [Params.θ,Params.k,form]
  fun_prop (disch := positivity)

theorem params_cont (h : Index (form v)) (ha : 0<v.2.1) :
    ContinuousAt (fun z => (form z).α) v ∧ ContinuousAt (fun z => (form z).β) v ∧
    ContinuousAt (fun z => (form z).f (form z).p) v := by
  have hv : 1+2*v.1.1≠0 := h.bank.ne'
  have hu : 1-v.1.1≠0 := h.k_pos.ne'
  unfold Params.α Params.β Params.f Params.p Params.R
  simp only [Params.k,Params.xNull_eq,Params.t,form]
  refine ⟨?_,?_,?_⟩ <;> fun_prop (disch := positivity)

theorem Index.stays (h : Index (form v)) : ∀ᶠ z in 𝓝 v,Index (form z) := by
  have hc : ContinuousAt (fun z : Patch => z.1.1) v := continuousAt_fst.fst
  filter_upwards [hc.eventually_mem (Ioo_mem_nhds h.low h.high),hc.eventually_ne h.ne,
    continuousAt_fst.snd.eventually_ne h.force,(theta_cont h).eventually_mem (Ioi_mem_nhds h.theta)]
    with z hh he hv ht
  exact ⟨hh.1,hh.2,he,hv,ht⟩

theorem Area.closed {ι : Type*} {l : Filter ι} [NeBot l] {q : ι → Params}
    (h : Index p) (hp : Tendsto (fun i => code (q i)) l (𝓝 (code p))) (hh : ∀ᶠ i in l,Area (q i)) : Area p := by
  have ha := hp.snd_nhds.fst_nhds
  have hq := hp.fst_nhds.fst_nhds
  have hr := hp.fst_nhds.snd_nhds
  have hs : 2≤p.A := ge_of_tendsto ha (hh.mono fun _ h => h.large.le)
  obtain ⟨hm,hb,hf⟩ := params_cont (v:=code p) h (show 0<p.A by linarith)
  have ht := (theta_cont (v:=code p) h).tendsto.comp hp
  have hm := hm.tendsto.comp hp
  have hb := hb.tendsto.comp hp
  have hf := hf.tendsto.comp hp
  refine ⟨h,?_,ge_of_tendsto hm (hh.mono fun _ h => h.alpha),?_,?_,?_,?_⟩
  · exact ge_of_tendsto (((hq.const_mul 2).const_add 1).mul (ha.const_add 1)) (hh.mono fun _ h => h.strength)
  · exact le_of_tendsto_of_tendsto (((ha.const_add 1).const_mul 2).mul ht) hb (hh.mono fun _ h => h.beta)
  · exact le_of_tendsto_of_tendsto (hb.mul hf) ht (hh.mono fun _ h => h.cut)
  · intro hx
    apply le_of_tendsto_of_tendsto ((hb.add hm).mul hf) ht
    filter_upwards [hh,hq.eventually (Iio_mem_nhds hx)] with n hn hq using hn.least hq
  intro hx
  apply le_of_tendsto_of_tendsto hm (ha.mul (hb.sub ht))
  filter_upwards [hh,hr.eventually (Iio_mem_nhds hx)] with n hn hc using hn.top hc

end Chambers.Ascend.Basin