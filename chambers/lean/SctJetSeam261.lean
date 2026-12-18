import SctJetKey261
import SctJetWide261

/-! A strict direction on the closed seam propagates
    the closure of the same regular chamber. In the
    auxiliary coordinates the two opening amounts
    are constant along each lifted regular path. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Cut
variable (P : Base) (L : ℝ→Base)

def bridge (x : Base×ℝ) := lock (key (L x.2)+(key x.1-key P))
def speed (x : Base×ℝ) := fderiv ℝ (bridge P L) x (0,-1)
theorem middle (s : ℝ) : bridge P L (P,s)=L s := by simp [bridge,lock_key]
variable {P L} {Q E : Base} {s : ℝ} {f : Coeff}

theorem bridge_start (hl : L 0=P) : bridge P L (Q,0)=Q := by
  unfold bridge
  rw [hl,add_sub_cancel,lock_key]

theorem bridge_smooth (hl : L 0=P) (ha : 0<P.a) (hc : ContDiffAt ℝ 1 L 0) :
    ContDiffAt ℝ 1 (bridge P L) (P,0) := by
  let R:=fun x : Base×ℝ=>key (L x.2)+(key x.1-key P)
  have h₁ : ContDiffAt ℝ 1 key (L 0) := by rw [hl];exact continuous_key P ha.ne'
  have h₂ : ContDiffAt ℝ 1 R (P,0) :=
    ((h₁.comp 0 hc).comp (P,0) contDiffAt_snd).add
    (((continuous_key P ha.ne').comp (P,0) contDiffAt_fst).sub contDiffAt_const)
  have h₃ : R (P,0)=key P:=by simp [R,hl]
  have h₄ : ContDiffAt ℝ 1 lock (R (P,0)):=by rw [h₃];exact continuous_lock _ ha.ne'
  exact h₄.comp _ h₂

theorem backward_diff (hc : DifferentiableAt ℝ (bridge P L) (Q,s)) :
    HasDerivAt (fun t : ℝ=>bridge P L (Q,s-t)) (speed P L (Q,s)) 0 := by
  have hd : HasDerivAt (fun t : ℝ=>(Q,s-t)) (0,-1) 0:=
    (hasDerivAt_const 0 Q).prodMk ((hasDerivAt_id' 0).const_sub s)
  exact hc.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)

theorem bridge_rate (hc : DifferentiableAt ℝ (bridge P L) (P,0))
    (hd : HasDerivAt (fun t=>L (-t)) E 0) : speed P L (P,0)=E := by
  have h:=backward_diff hc
  simp only [middle,zero_sub] at h
  exact h.unique hd

theorem bridge_open (hx : seam P) (hs : seam (L s)) (hh : opened Q) : opened (bridge P L (Q,s)) := by
  unfold opened bridge;rw [key_lock]
  change 0<(key (L s)).b+((key Q).b-(key P).b) ∧ 0<(key (L s)).d+((key Q).d-(key P).d)
  simpa only [hx.1,hx.2,hs.1,hs.2,sub_zero,zero_add] using (show 0<(key Q).b ∧ 0<(key Q).d from hh)

theorem robust.moves (hr : robust P E) (hp : full P) (ht : 0<P.d) (hl : L 0=P)
    (hc : ContDiffAt ℝ 1 L 0) (hd : HasDerivAt (fun t=>L (-t)) E 0)
    (hs : ∀ᶠ s in 𝓝 (0:ℝ),seam (L s)) :
    ∀ᶠ x in 𝓝 (P,(0:ℝ)), DifferentiableAt ℝ (bridge P L) x ∧ (opened x.1 →
      opened (bridge P L x) ∧ admiss (bridge P L x) ∧ ∃ V,works (bridge P L x) (speed P L x) V) := by
  have hm:=bridge_smooth hl hp.1 hc
  have hD : ContinuousAt (speed P L) (P,0) := (hm.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have h₁ := hm.continuousAt.tendsto
  rw [middle,hl] at h₁
  have h₂ := hD.tendsto
  rw [bridge_rate (hm.differentiableAt one_ne_zero) hd] at h₂
  have h₃ : Continuous Base.d := by unfold Base.d;fun_prop
  have h₄ : seam P:=hl ▸ hs.self_of_nhds
  filter_upwards [hm.eventually (by simp),(h₁.prodMk_nhds h₂).eventually hr,
    h₁.eventually ((open_full.eventually_mem hp).and (h₃.continuousAt.eventually_const_lt ht)),
    (continuous_snd.tendsto (P,(0:ℝ))).eventually hs] with x hx he hf hs
  refine ⟨hx.differentiableAt one_ne_zero,fun hh=>?_⟩
  have h₅ : opened (bridge P L x) := bridge_open h₄ hs hh
  have hv:=h₅.valid hf.1
  exact ⟨h₅,⟨hv,hf.1.2.2.2,hf.2⟩,he hv.gap⟩

theorem adheres.continue_past (h : adheres P f) (hr : robust P E) (hp : full P) (ht : 0<P.d)
    (hl : L 0=P) (hc : ContDiffAt ℝ 1 L 0) (hd : HasDerivAt (fun t=>L (-t)) E 0)
    (hs : ∀ᶠ s in 𝓝 (0:ℝ),seam (L s)) : ∀ᶠ t in 𝓝[>] (0:ℝ),adheres (L t) f := by
  have he:=hr.moves hp ht hl hc hd hs
  rw [nhds_prod_eq] at he
  obtain ⟨A,hA,B,hB,hg⟩:=eventually_prod_iff.mp he
  obtain ⟨a,b,hb,h₀⟩:=mem_nhds_iff_exists_Ioo_subset.mp hB
  filter_upwards [show ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 b from Ioo_mem_nhdsGT hb.2] with t ht
  have hx {x : ℝ} (hx : x∈Icc 0 t) := h₀ ⟨hb.1.trans_le hx.1,hx.2.trans_lt ht.2⟩
  have hdiff := (hg hA.self_of_nhds (hx (right_mem_Icc.mpr ht.1.le))).1
  have hcont : ContinuousAt (fun Q=>bridge P L (Q,t)) P :=
    hdiff.continuousAt.comp (f:=fun Q:Base=>(Q,t)) (continuousAt_id.prodMk continuousAt_const)
  have hv:=hcont.tendsto
  rw [middle] at hv
  apply mem_closure_iff_frequently.mpr
  apply hv.frequently
  apply ((mem_closure_iff_frequently.mp h).and_eventually hA).mono
  rintro Q ⟨⟨h₁,h₂,h₃⟩,hQ⟩
  let U:=fun s=>bridge P L (Q,s)
  have hh (x) (h : x∈Icc 0 t) := hg hQ (hx h)
  have hu : ContinuousOn U (Icc 0 t):=fun x hx=>
    ((hh x hx).1.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hstart : U 0=Q:=bridge_start hl
  refine ⟨((hh _ (right_mem_Icc.mpr ht.1.le)).2 h₁).1,?_⟩
  apply reaches ht.1.le hu (fun x hx=>((hh x hx).2 h₁).2.1) _ (hstart.symm ▸ h₂) (hstart.symm ▸ h₃)
  intro x hx
  obtain ⟨hc,he⟩:=hh _ (Ioc_subset_Icc_self hx)
  obtain ⟨V,hV⟩:=(he h₁).2.2
  exact ⟨_,V,backward_diff hc,hV⟩
end Chambers.Sct.Cut