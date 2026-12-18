import AscendBasinRise261
import AscendBasinWaves261

/-! No multiple strong return is possible under
the four strict displacement signs. This bypasses
any exceptional-index cubic restriction. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Waves
open FourCycles One.Stable
variable {p : Params} {m : Plane} {L I J R x : ℝ} (w : Waves p m L I J R) (hp : SinkMode p)
include w hp

theorem simple (h : Cross p m x) : deriv (δ p m) x≠0 := by
  intro hn
  obtain ⟨a,ha,hs,he,_⟩ := branch (p:=p) (v:=base p) hp.range.2.2.2 h.pos h.zero
    (good_det (enclosed_good h.surrounds h.zero))
  let D := gapD p a
  let t := (x,base p)
  obtain ⟨hd,hr,hb,hq⟩ := action hp ha hs h w.sink hn
  obtain ⟨hf,hg⟩ := changes hd hr hb hq
  have h₀ : D t=0 := by simp only [D,t,gapD,original,ha];exact sub_eq_zero.mpr h.fix
  have hu : x∈Ioo L R := by
    rcases w.locate h with ⟨hl|hl,_⟩|⟨hl,_⟩
    · exact ⟨hl.1,hl.2.trans (w.ij.trans w.jr)⟩
    · exact ⟨(w.li.trans w.ij).trans hl.1,hl.2⟩
    exact ⟨w.li.trans hl.1,hl.2.trans w.jr⟩
  have ht : ∀ᶠ z in 𝓝 t,D z=D t →
      ((z.1<I ∨ J<z.1) ∧ 0≤Motion.col D rad z) ∨ (z.1∈Ioo I J ∧ Motion.col D rad z≤0) := by
    filter_upwards [continuousAt_snd.eventually (w.keeps ha hs he),hd.eventually_analyticAt,
      continuousAt_fst.eventually_mem (Ioo_mem_nhds hu.1 hu.2)] with z hw hd hz he
    have hx' : Cross (fit p z.2) (a z.2) z.1 :=
      ⟨hw.zero,hw.pos,hw.ret _ ⟨hz.1.le,hz.2.le⟩,sub_eq_zero.mp (he.trans h₀)⟩
    have hc : deriv (δ (fit p z.2) (a z.2)) z.1=Motion.col D rad z := radial hd.differentiableAt
    rw [←hc]
    rcases hw.locate hx' with ⟨hl|hl,hs⟩|hh
    · exact .inl ⟨.inl hl.2,hs⟩
    · exact .inl ⟨.inr hl.1,hs⟩
    exact .inr hh
  rcases w.locate h with ⟨hl,_⟩|⟨hl,_⟩
  · have hh : ∀ᶠ z in 𝓝 t,z.1<I ∨ J<z.1 := by
      rcases hl with hl|hl
      · exact (continuousAt_fst.eventually_mem (Iio_mem_nhds hl.2)).mono fun _ h => .inl h
      exact (continuousAt_fst.eventually_mem (Ioi_mem_nhds hl.1)).mono fun _ h => .inr h
    obtain ⟨z,⟨h₁,h₂⟩,he,hs⟩ := (hf.and_eventually (ht.and hh)).exists
    rcases he h₁ with h|h
    · exact h₂.not_ge h.2
    exact hs.elim (fun hh => hh.not_ge h.1.1.le) (fun hh => hh.not_ge h.1.2.le)
  have hh : ∀ᶠ z in 𝓝 t,z.1∈Ioo I J := continuousAt_fst.eventually_mem (Ioo_mem_nhds hl.1 hl.2)
  obtain ⟨z,⟨h₁,h₂⟩,he,hs⟩ := (hg.and_eventually (ht.and hh)).exists
  rcases he h₁ with h|h
  · exact h.1.elim (fun hh => hh.not_ge hs.1.le) (fun hh => hh.not_ge hs.2.le)
  exact h₂.not_ge h.2

end Chambers.Ascend.Basin.Waves