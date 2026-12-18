import OvalCapture261

/-! Lower-orbit absence propagates down a shear interval. Closedness
    and right persistence of presence preclude a last parameter. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence
open Offset (Raw)
open Tests (chart)
variable {p : Raw} {m n : Plane} {a b : ℝ}

def shear (p : Raw) (t : ℝ) : Raw := {p with B:=p.B+t,j:=p.j+t*p.g}
@[simp] theorem shear_zero (p : Raw) : shear p 0=p := by simp [shear]
@[simp] theorem opp_shear (p : Raw) (t : ℝ) : opp (shear p t)=shear (opp p) t := rfl
theorem shear_top (p : Raw) (t : ℝ) : chart (shear p t)=(chart p).tipped t := rfl

theorem Ends.presence_right (h : Ends p m n) (ht : 0<tr p.make n) (hc : Carries p n) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Carries (shear p t) n := by
  have he : (chart (Fence.opp p)).field.eval (-n)=0 := by rw [←Tests.spec,field_eval];exact h.opp.top
  have hd : (chart (Fence.opp p)).field.trace (-n)<0 := by rw [←Tests.spec,field_trace,opp_tr];exact neg_neg_of_pos ht
  filter_upwards [FourCycles.Perko.Chart.tipped_keeps_sink he h.opp.high hd hc.opp] with t hv
  exact carries_opp.mp hv

theorem no_last {p : ℝ → Raw} (hc : Continuous (fun t => (p t).make))
    (hs : ∀ x t, p (x+t)=shear (p x) t) (he : ∀ t∈Icc a b, Ends (p t) m n)
    (hn : ∀ t∈Icc a b, 0<tr (p t).make n) (hr : ¬Carries (p b) n) :
    ∀ t∈Icc a b, ¬Carries (p t) n := by
  let S := {t | t∈Icc a b ∧ Carries (p t) n}
  have hcl : IsClosed S := by
    apply isOpen_compl_iff.mp
    rw [isOpen_iff_mem_nhds]
    intro t ht
    by_cases hu : t∈Icc a b
    · have hp := he t hu
      have hl := hp.stays_absent (hn t hu).ne' (fun e => ht ⟨hu,e⟩)
      filter_upwards [(hc.tendsto t).eventually hl] with x hx hv
      exact hx (p x) rfl n hp.low hv.2
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hu] with x hx hv using hx hv.1
  have hco : IsCompact S := isCompact_Icc.of_isClosed_subset hcl (fun x hx => hx.1)
  intro t ht h
  obtain ⟨v,hv,hu⟩ := hco.exists_isGreatest ⟨t,ht,h⟩
  have hb : v<b := hv.1.2.lt_of_ne (fun e => hr (e ▸ hv.2))
  have hl := (he v hv.1).presence_right (hn v hv.1) hv.2
  obtain ⟨w,hw,hh⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 (b-v) from Ioo_mem_nhdsGT (sub_pos.mpr hb)).and hl).exists
  have hvw : v+w∈S := ⟨⟨hv.1.1.trans (le_add_of_nonneg_right hw.1.le),by linarith only [hw.2]⟩,by rw [hs];exact hh⟩
  exact (lt_add_of_pos_right v hw.1).not_ge (hu hvw)
end Chambers.Fence
