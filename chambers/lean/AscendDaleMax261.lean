import AscendDaleFuture261
import AscendMixedBefore261

/-! The complete future of a moving point is invariant in
backward time even at its accumulation points. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles Confinement
open Bautin (model)
open Bautin.Sky (Flight)
open Bautin.Sky.Flight (future)
variable {p : Params} {m : Plane} {x : ℝ} {u : Flight p} {z : ℝ → Space} {v : Space}

theorem travel_future (h : Solution (model p) z) (hv : v∈future z) :
    ∃ w, Solution (model p) w ∧ w 0=v ∧ future w⊆future z := by
  obtain ⟨a,ha,ht⟩ := mem_closure_iff_seq_limit.mp hv
  choose r hr he using ha
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hl : (l:Filter ℕ)≤atTop := Ultrafilter.of_le _
  have hd (n : ℕ) := h.shift (r n)
  obtain ⟨w,hw,hw'⟩ := Solution.extract (l:=l) (Eventually.of_forall hd) tendsto_const_nhds
  have heq : w 0=v := tendsto_nhds_unique (hw' 0) (by simpa only [zero_add,he] using ht.mono_left hl)
  refine ⟨w,hw,heq,closure_minimal ?_ isClosed_closure⟩
  rintro _ ⟨t,h₀,rfl⟩
  exact isClosed_closure.mem_of_tendsto (hw' t) (Eventually.of_forall (fun n =>
    subset_closure ⟨t+r n,show 0≤t+r n from add_nonneg h₀ (hr n),rfl⟩))

theorem future_max (hz : Trajectory (model p) z) (hp : future z⊆u.inside)
    (he : affine (z 0)=launch m x) :
    ∃ (r : ℝ) (v : Space), x≤r ∧ v∈future z ∧ affine v=launch m r ∧
      ∀ y a, a∈future z → affine a=launch m y → y≤r := by
  have hc : IsCompact (affine '' future z) := (Bautin.Sky.Flight.compact_future hz.solution).image_of_continuousOn
    (fun a ha => (Wheel.chart_cont (hp ha).1).continuousWithinAt)
  let T := affine '' future z ∩ {a : Plane | a.2=m.2}
  have h₀ : z 0∈future z := subset_closure ⟨0,by simp,rfl⟩
  have hx : launch m x∈T := ⟨⟨_,h₀,he⟩,by simp [launch]⟩
  have hh : IsCompact T := hc.inter_right (isClosed_eq continuous_snd continuous_const)
  obtain ⟨b,⟨⟨w,hw,hew⟩,hy⟩,hb⟩ := hh.exists_isMaxOn ⟨_,hx⟩ continuous_fst.continuousOn
  have h₁ : b=launch m (b.1-m.1) := Prod.ext (by simp [launch]) (by simpa [launch] using hy)
  have hu : ∀ s, launch m s∈T → s≤b.1-m.1 := by
    intro s hs
    have hv : m.1+s≤b.1 := hb hs
    linarith only [hv]
  exact ⟨_,w,hu x hx,hw,hew.trans h₁,fun y a h₁ h₂ => hu y ⟨⟨a,h₁,h₂⟩,by simp [launch]⟩⟩

end Chambers.Ascend
