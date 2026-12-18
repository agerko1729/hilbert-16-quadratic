import DuplexLane261

/-! Localization of every obstruction uses the genuine
periodic images and the marked ultrafilter limit theorem. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Two
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Ascend.Motion (col col_reg)
variable {p : Params} {m w : Plane} {r : ℝ}

def Branch.D (a : Branch p w m) (z : ℝ × Plane) := σ (slide p z.2) (a.mark z.2) z.1

theorem drv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : ℝ × E → ℝ}
    {z : ℝ × E} (h : AnalyticAt ℝ D z) :
    HasDerivAt (fun x => D (x,z.2)) (col D (1,0) z) z.1 :=
  h.differentiableAt.hasFDerivAt.comp_hasDerivAt z.1 ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))

theorem Branch.smooth (a : Branch p w m) (h : Cross (slide p w) m r) :
    AnalyticAt ℝ a.D (r,w) ∧ ∀ᶠ z : ℝ × Plane in 𝓝 (r,w), HasRay (slide p z.2).field (a.mark z.2) z.1 :=
  Ascend.regular_ray (Two.smooth p).contDiffAt.analyticAt a.reg
    (by rw [a.at_w];exact h.ray) (by rw [a.at_w];exact h.zero)

theorem Branch.localize (a : Branch p w m) (h : Hub (slide p w))
    (F : Neutral (slide p w)) (ht : Touch (slide p w) m r) {H : ℝ × Plane → Prop}
    (hr : ∀ᶠ z in 𝓝 (r,w),H z) :
    ∀ᶠ u in 𝓝 w, ∀ t,Touch (slide p u) (a.mark u) t → H (t,u) := by
  let S := {u | ∃t,Touch (slide p u) (a.mark u) t ∧ ¬H (t,u)}
  have ha : w∉closure S := by
    intro he
    obtain ⟨g,hg,hg'⟩ := mem_closure_iff_seq_limit.mp he
    choose t hp hu using hg
    let l : Ultrafilter ℕ := Ultrafilter.of atTop
    have hk : Tendsto g (l:Filter ℕ) (𝓝 w) := hg'.mono_left (Ultrafilter.of_le _)
    have hm : Tendsto (a.mark ∘ g) (l:Filter ℕ) (𝓝 m) := by simpa only [a.at_w] using a.reg.continuousAt.tendsto.comp hk
    obtain ⟨b,hb,h₁,h₂⟩ := F.domain h
    obtain ⟨s,hs,he|he⟩ := Ascend.limit_ray ((field_cont p).continuousAt.tendsto.comp hk) hm
      (Ascend.Box.of_domain hb h₁ h₂) h.toBay.ascend h.short ht.1.zero (h.above ht.1.zero ht.1.pos)
      (fun i => (hp i).1)
    · exact (h.upper ht.1.zero ht.1.pos).2.ne' he.2
    have hv := hs.prodMk_nhds hk
    have hh := (a.smooth he).1
    have hd : col a.D (1,0) (s,w)=0 := by
      apply tendsto_nhds_unique ((col_reg hh _).continuousAt.tendsto.comp hv)
      apply tendsto_const_nhds.congr'
      filter_upwards [hv.eventually hh.eventually_analyticAt] with i hi
      exact ((hp i).2.symm.trans (drv hi).deriv)
    have hh' := (drv hh).deriv.trans hd
    change deriv (σ (slide p w) (a.mark w)) s=0 at hh'
    rw [a.at_w] at hh'
    have eq := h.unique_touch ⟨he,hh'⟩ ht
    rw [eq] at hv
    obtain ⟨i,hi⟩ := (hv.eventually hr).exists
    exact hu i hi
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds ha] with u hu t ht'
  by_contra he
  exact hu (subset_closure ⟨t,ht',he⟩)

theorem Branch.capture (a : Branch p w m) (h : Last p w) (ht : Touch (slide p w) m r)
    {H : ℝ × Plane → Prop} (hr : ∀ᶠ z in 𝓝 (r,w),H z) :
    ∀ᶠ u in 𝓝 w, u∈sheet p → F p u∉U → ∃ t,Touch (slide p u) (a.mark u) t ∧ H (t,u) := by
  have hw := h.blocked.2.1
  filter_upwards [persists hw,a.zeros,a.localize hw h.blocked.2.2.1.some ht hr] with u hu he hv hk hn
  obtain ⟨G⟩ := hu.blocked (h.toStart.side hk) hn
  obtain ⟨t,ht'⟩ := G.touch
  rw [hu.only G.zero he.1 G.high he.2] at ht'
  exact ⟨t,ht',hv _ ht'⟩
end Chambers.Fence.Two