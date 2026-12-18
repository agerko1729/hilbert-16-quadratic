import AscendEachEnvelope261

/-! Exchange the two charts, and test paths only at their
    possible first regularity failures. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles (Params)
open Bautin (model)
open Chambers.Affine
variable {p : Params} {x : U} {v : Base}

def mirrorX (x : U) : U := ⟨-x.val,(neg_U _).mpr x.2⟩
@[simp] theorem mirrorX_twice (x : U) : mirrorX (mirrorX x)=x := Subtype.ext (neg_neg _)

theorem Interior.flip (h : Interior x p) : Interior (mirrorX x) p.flipped :=
  ⟨h.1.flip,(joined_reverse h.2).trans (exchange_join h.1.toLargerSide h.1.live)⟩

def switch (p : Params) (v : Base) := base (fit p v).flipped
theorem switch_eq (p : Params) (v : Base) : fit p.flipped (switch p v)=(fit p v).flipped := rfl
theorem switch_reg (hw : LargerSide p) : AnalyticAt ℝ (switch p) (base p) := by
  have hv : 0<p.A := hw.pos
  apply ContDiffAt.analyticAt
  unfold switch
  simp only [base,Params.flipped,fit]
  fun_prop (disch:=positivity)

theorem Close.flip (h : Close x p) : Close (mirrorX x) p.flipped := by
  obtain ⟨v,hv,hl⟩ := mem_closure_iff_seq_limit.mp h
  apply mem_closure_of_tendsto ((switch_reg h.side).continuousAt.tendsto.comp hl)
  exact Eventually.of_forall fun i=>(hv i).flip

theorem Close.bottom (h : Close x p) : 0≤p.R (-1) := by
  have ht := h.flip.top
  rw [flipped_top h.side,le_div_iff₀ (sq_pos_of_pos h.side.pos),zero_mul] at ht
  exact ht

theorem Interior.near (h : Interior x p) : slice x p∈𝓝 (base p) := by
  have he := ((fit_cont p).tendsto (base p)).eventually (Duet.Hyper.near_join h.1.live)
  filter_upwards [he,continuousAt_fst.eventually_mem (Ioi_mem_nhds h.1.pos)] with u hu hh
  exact ⟨h.1.join (larger_fit h.1.toLargerSide hh) hu,h.2.trans hu⟩

theorem Close.live (h : Close x p) (hh : model p∈U) : Interior x p := by
  have he := ((fit_cont p).tendsto (base p)).eventually (Duet.Hyper.near_join hh)
  obtain ⟨v,hv,hw⟩ := mem_closure_iff_nhds.mp h _ he
  exact ⟨hw.1.join h.side hv.symm,hw.2.trans hv.symm⟩

theorem follow {g : ℝ → Base} {a b : ℝ} (h : g a∈slice x p) (hc : ∀t∈Icc a b,ContinuousAt g t)
    (hu : ∀t∈Ioc a b,Close x (fit p (g t)) → model (fit p (g t))∈U) :
    ∀t∈Icc a b,g t∈slice x p := by
  apply forever (Q:=fun t=>g t∈slice x p) h
  · intro t ht hg
    have he : slice x p∈𝓝 (g t) := Interior.near hg
    exact ((hc t ht).eventually_mem he).mono fun _ h _=>h
  intro t ht hg
  have he : g t∈closure (slice x p) := by
    apply mem_closure_of_tendsto ((hc _ (Ioc_subset_Icc_self ht)).tendsto.mono_left
      (show 𝓝[<] t≤𝓝 t from nhdsWithin_le_nhds))
    filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
    exact hg _ (Ioo_subset_Ico_self hs)
  exact Close.live he (hu _ ht he)

end Chambers.Ascend.Duets.OneEach