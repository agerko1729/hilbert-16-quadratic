import TraceTilt261

/-! Every joined pair on the same closed side of the
ordinary trace walls has a common uniform detuning. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.TraceWall
variable {d e : ℝ}

theorem local_wall (x : S) (hx : x ∈ locus d e) :
    ∀ᶠ v in 𝓝 ((0:ℝ),x), v.2 ∈ locus d e → 0 < v.1 → (tilt d e v.1 v.2).1 ∈ U := by
  have he := (continuous_tilt d e).tendsto (0,x)
  change Tendsto _ _ (𝓝 (tilt d e 0 x)) at he
  rw [zero] at he
  filter_upwards [he.eventually hx.near] with v hv h ht
  exact hv (h.strict ht)

theorem lifts {x y : S} (h : JoinedIn (locus d e) x y) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), JoinedIn U (tilt d e t x).1 (tilt d e t y).1 := by
  obtain ⟨γ,hγ⟩ := h
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ v ∈ range γ, v ∈ locus d e → 0 < t → (tilt d e t v).1 ∈ U := by
    apply (isCompact_range γ.continuous).eventually_forall_of_forall_eventually
    rintro _ ⟨t,rfl⟩
    exact local_wall _ (hγ t)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t hd hp
  have hg : Continuous (fun v : S => (tilt d e t v).1) :=
    ((continuous_tilt d e).comp (continuous_const.prodMk continuous_id)).fst
  exact ⟨γ.map hg,fun r => hd _ (mem_range_self r) (hγ r) hp⟩

theorem attach (d e : ℝ) (x : S) (hx : x.1 ∈ U) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), JoinedIn U x.1 (tilt d e t x).1 := by
  have he := tilt_at d e x
  have hu := (he.tendsto 0).eventually (open_U.mem_nhds (show (tilt d e 0 x).1 ∈ U by rwa [zero]))
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp hu
  filter_upwards [(gt_mem_nhds hr).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t hd hp
  have hg : Continuous (fun s : ℝ => (tilt d e (s*t) x).1) := he.comp (continuous_id.mul continuous_const)
  apply JoinedIn.ofLine hg.continuousOn (by simp [zero]) (by simp)
  rintro _ ⟨s,ht,rfl⟩
  apply hh
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg ht.1 hp.le)]
  exact lt_of_le_of_lt (mul_le_of_le_one_left hp.le ht.2) hd

theorem joins {x y : S} (h : JoinedIn (locus d e) x y) (hx : x.1 ∈ U) (hy : y.1 ∈ U) :
    JoinedIn U x.1 y.1 := by
  obtain ⟨_,h₀,h₁,h₂⟩ := ((attach d e x hx).and ((lifts h).and (attach d e y hy))).exists
  exact (h₀.trans h₁).trans h₂.symm
end Chambers.TraceWall
