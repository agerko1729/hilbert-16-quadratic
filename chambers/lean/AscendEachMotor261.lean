import AscendEachPressure261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles Confinement One.Stable Motion
open Bautin (model)
open Bautin.Sky (Pure Flight)
variable {p : Params} {x : U} {a : Base → Plane} {m : Plane} {s r : ℝ}

structure Stride (p : Params) (g : ℝ → Base) (t : ℝ) : Prop where
  speed : ∃d, HasDerivAt g d t ∧ Gain (fit p (g t)) d
  prior : ∀ᶠ s in 𝓝[<] (0:ℝ), (g t).1≤(g (s+t)).1
  top : 0<height p (g t)
  guard : ¬Danger (fit p (g t))

theorem persist {g : ℝ → Base} {T : ℝ} (h : g 0∈slice x p)
    (hc : ∀t∈Icc 0 T,ContinuousAt g t ∧ Support x (fit p (g t)))
    (hu : ∀t∈Ioc 0 T,Stride p g t) :
    ∀t∈Icc 0 T,g t∈slice x p := by
  apply forever (Q:=fun t=>g t∈slice x p) h
  · intro t ht hg
    have he : slice x p∈𝓝 (g t) := Interior.near hg
    exact ((hc t ht).1.eventually_mem he).mono fun _ h _=>h
  intro t ht hg
  obtain ⟨hk,hs⟩ := hc _ (Ioc_subset_Icc_self ht)
  have he : Close x (fit p (g t)) := by
    apply mem_closure_of_tendsto (hk.tendsto.mono_left
      (show 𝓝[<] t≤𝓝 t from nhdsWithin_le_nhds))
    filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
    exact hg _ (Ioo_subset_Ico_self hs)
  have hp := hu _ ht
  refine he.keep hs hp.top hp.guard ?_
  rintro ⟨w⟩
  let f := fun s=>g (s+t)
  obtain ⟨d,hd,hD⟩ := hp.speed
  have hv : HasDerivAt f d 0 := by
    simpa only [Function.comp_def,one_smul] using hd.scomp_of_eq 0 ((hasDerivAt_id' 0).add_const t) (by simp)
  have hf := hold he.side he.top hs.size hs.room w hv (show f 0=g t by simp [f]) hD hp.prior
  obtain ⟨s,hs,hF⟩ := ((show ∀ᶠs in 𝓝[<] (0:ℝ),s∈Ioo (-t) 0 from Ioo_mem_nhdsLT (neg_neg_of_pos ht.1)).and hf).exists
  have hw := (hg (s+t) (by constructor <;> linarith [hs.1,hs.2])).1
  exact hw.flip.unfenced (hF hw.toLargerSide)

/-- Include the initial state as a parameter so descent lasts for a
    fixed positive time all along an approaching sequence. -/
theorem Minimal.descend {E : Type*} [NormedAddCommGroup E] {o : E} {K : Set E}
    (h : Minimal x p) (hK : o∈closure K) (g : E × ℝ → Base) (h₀ : g (o,0)=base p)
    (hc : ∀ᶠz in 𝓝 (o,(0:ℝ)), ContinuousAt g z)
    (hi : ∀ᶠv in 𝓝 o,v∈K → g (v,0)∈slice x p)
    (hu : ∀ᶠz in 𝓝 (o,(0:ℝ)),z.1∈K → 0<z.2 → Stride p (fun t=>g (z.1,t)) z.2)
    (hm : ∀ᶠt in 𝓝[>] (0:ℝ),mass (fit p (g (o,t)))<mass p) : False := by
  have hw := hc.self_of_nhds.tendsto
  rw [h₀] at hw
  obtain ⟨T,hT,hg⟩ := Motion.duration (hc.and ((hw.eventually h.alert.support).and hu))
  obtain ⟨t,ht,hd⟩ := ((show ∀ᶠs in 𝓝[>] (0:ℝ),s∈Ioo 0 T from Ioo_mem_nhdsGT hT).and hm).exists
  have hg' := (hg.self_of_nhds t (Ioo_subset_Icc_self ht)).1
  have hh : ContinuousAt (fun v=>mass (fit p (g (v,t)))) o :=
    (mass_cont p).continuousAt.comp (hg'.comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl)
  obtain ⟨v,⟨hv,hw,hb⟩,hk⟩ := mem_closure_iff_nhds.mp hK _ (hi.and (hg.and (hh.eventually_mem (Iio_mem_nhds hd))))
  have hp : ∀s∈Icc 0 T,g (v,s)∈slice x p := by
    apply persist (g:=fun s=>g (v,s)) (hv hk)
    · intro s hs;exact ⟨(hw _ hs).1.comp (continuousAt_const.prodMk continuousAt_id),(hw _ hs).2.1⟩
    exact fun _ hs=>(hw _ (Ioc_subset_Icc_self hs)).2.2 hk hs.1
  exact hb.not_ge (h.least _ (hp _ (Ioo_subset_Icc_self ht)) (hw _ (Ioo_subset_Icc_self ht)).2.1.deep.le)

end Chambers.Ascend.Duets.OneEach
