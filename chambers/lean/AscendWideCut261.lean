import AscendWideEnds261
import AscendWideGeometry261

/-! A uniform forward motion contradicts the greatest attainable
first coordinate. A sufficiently negative constant cutoff works
for the calibrated pressure direction. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles (Params)
open Bautin (model)
variable {p : Params} {E : ℝ}

namespace WideLast
variable (h : WideLast p E) (hp : LargerSide p)
include h hp

theorem obstruction {u : ℕ → ℝ → Base} {T y : ℝ} (ht : 0<T) (hy : 0<y)
    (hv : ∀ᶠ n in (tail:Filter ℕ), u n 0=h.v n ∧ ContinuousOn (u n) (Icc 0 T) ∧
        ∀ t∈Icc 0 T, (u n t).1=(h.v n).1+t*y ∧ E≤(u n t).2.1 ∧
          ¬circuit (model (fit p (u n t))) ∧ 0≤(fit p (u n t)).β ∧ ∃ m, Nonempty (Stack (fit p (u n t)) m)) : False := by
  have hg : h.u.1-T*y < h.u.1 := sub_lt_self _ (mul_pos ht hy)
  obtain ⟨n,⟨h₀,hc,hs⟩,hn⟩ := (hv.and (h.near.fst_nhds.eventually (Ioi_mem_nhds hg))).exists
  let F := fun t => model (fit p (u n t))
  have hu : ∀ t∈Icc 0 T, F t∈U := by
    intro t htc
    obtain ⟨ha,_,hn,hb,m,⟨s⟩⟩ := hs t htc
    apply s.full_regular (larger_fit hp ?_) hb hn
    rw [ha]
    exact add_pos_of_pos_of_nonneg (hp.pos.trans_le (h.members n).1) (mul_nonneg htc.1 hy.le)
  have hf : ContinuousOn F (Icc 0 T) := (fit_cont p).comp_continuousOn hc
  have hj : JoinedIn U (F 0) (F T) := by
    have hb := ((convex_Icc (0:ℝ) T).isPathConnected ⟨0,le_rfl,ht.le⟩).image' hf
    exact (hb.joinedIn _ (mem_image_of_mem _ ⟨le_rfl,ht.le⟩) _ (mem_image_of_mem _ ⟨ht.le,le_rfl⟩)).mono
      (image_subset_iff.mpr hu)
  have ha : h.u.1<(u n T).1 := by
    rw [(hs T ⟨ht.le,le_rfl⟩).1]
    exact sub_lt_iff_lt_add.mp hn
  have he : F 0=model (fit p (h.v n)) := by simp [F,h₀]
  rw [he] at hj
  have hx : u n T∈wideEligible p E :=
    ⟨h.initial.trans ha.le,(hs T ⟨ht.le,le_rfl⟩).2.1,(h.members n).2.2.1.trans hj,(hs T ⟨ht.le,le_rfl⟩).2.2.2⟩
  exact ha.not_ge (h.greatest _ hx)

theorem motion (hc : h.Clear) {x : ℝ} {P : Point → Prop} {g : Point × ℝ → Point} {y : ℝ}
    {x' : ℕ → ℝ} (hx : Tendsto x' tail (𝓝 x))
    (hy : 0<y) (hP : ∀ᶠ n in (tail:Filter ℕ), P (x' n,h.v n))
    (hs : ∀ᶠ w in 𝓝 (x,h.u), (g (w,0)).2=w.2)
    (hm : ∀ᶠ z in 𝓝 ((x,h.u),(0:ℝ)), ContinuousAt g z ∧
      (P z.1 → E≤z.1.2.2.1 → 0≤z.2 → (g z).2.1=z.1.2.1+z.2*y ∧ E≤(g z).2.2.1 ∧
        ∃ m, Nonempty (Stack (fit p (g z).2) m))) : False := by
  have hc' := h.clear_zone hc
  have he : (g ((x,h.u),0)).2=h.u := hs.self_of_nhds
  rw [←he] at hc'
  obtain ⟨T,hT,hg⟩ := Motion.duration (hm.and (hm.self_of_nhds.1.snd.eventually hc'))
  let w (n : ℕ) := (x' n,h.v n)
  have ht : Tendsto w tail (𝓝 (x,h.u)) := hx.prodMk_nhds h.near
  apply h.obstruction hp (u:=fun n t => (g (w n,t)).2) hT hy
  filter_upwards [ht.eventually hg,ht.eventually hs,hP] with n hg hs hP
  refine ⟨hs,?_,?_⟩
  · exact fun t ht => ((hg t ht).1.1.snd.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  intro t ht
  obtain ⟨ha,he,hf⟩ := (hg t ht).1.2 hP (h.members n).2.1 ht.1
  exact ⟨ha,he,(hg t ht).2.1,(hg t ht).2.2,hf⟩

end WideLast
end Chambers.Ascend
