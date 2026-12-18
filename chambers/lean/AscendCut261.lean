import AscendEnds261
import AscendColumns261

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

theorem Y_first {b : FourCycles.Positive.Profile} (h : Box p b) : 0<(Y p).2.1 := by
  change 0< -(p.k*p.A-1-p.q)/(1+p.A)
  have ha := h.basic.1
  exact div_pos (by unfold Params.k; linarith only [h.right_bound]) (by linarith)

theorem Y_second {b : FourCycles.Positive.Profile} (h : Box p b) (w : OneSide p)
    (he : p.e≤3*p.C) : 0<(Y p).2.2.1 := by
  have hv := mul_lt_mul_of_neg_left (show 1+p.A<3 by linarith [h.radius,h.roof]) w.down
  have ht : p.e/(1+p.A)<p.C := (div_lt_iff₀ (by linarith [w.pos])).mpr (by linarith only [he,hv])
  have hu : p.C≤(1-2*p.q)*p.C := by nlinarith only [mul_neg_of_pos_of_neg w.left w.down]
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr (ht.trans_le hu))
    (div_nonneg (mul_nonneg (le_max_right _ _) h.weak) (sq_nonneg _))

namespace Last
variable (h : Last p E) (hp : OneSide p)
include h hp

theorem obstruction {u : ℕ → ℝ → Base} {T y : ℝ} (ht : 0<T) (hy : 0<y)
    (hv : ∀ᶠ n in (tail:Filter ℕ), u n 0=h.v n ∧ ContinuousOn (u n) (Icc 0 T) ∧
        ∀ t∈Icc 0 T, (u n t).1=(h.v n).1+t*y ∧ E≤(u n t).2.1 ∧
          ∃ m, Nonempty (Stack (fit p (u n t)) m)) : False := by
  have hg : h.u.1-T*y < h.u.1 := sub_lt_self _ (mul_pos ht hy)
  obtain ⟨n,⟨h₀,hc,hs⟩,hn⟩ := (hv.and (h.near.fst_nhds.eventually (Ioi_mem_nhds hg))).exists
  let F := fun t => model (fit p (u n t))
  have hu : ∀ t∈Icc 0 T, F t∈U := by
    intro t htc
    obtain ⟨ha,_,m,⟨s⟩⟩ := hs t htc
    apply s.regular (one_fit hp ?_)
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
  have hx : u n T∈eligible p E :=
    ⟨h.initial.trans ha.le,(hs T ⟨ht.le,le_rfl⟩).2.1,(h.members n).2.2.1.trans hj,(hs T ⟨ht.le,le_rfl⟩).2.2⟩
  exact ha.not_ge (h.greatest _ hx)

theorem motion {x : ℝ} {P : Point → Prop} {g : Point × ℝ → Point} {y : ℝ}
    {x' : ℕ → ℝ} (hx : Tendsto x' tail (𝓝 x))
    (hy : 0<y) (hP : ∀ᶠ n in (tail:Filter ℕ), P (x' n,h.v n))
    (hs : ∀ᶠ w in 𝓝 (x,h.u), (g (w,0)).2=w.2)
    (hm : ∀ᶠ z in 𝓝 ((x,h.u),(0:ℝ)), ContinuousAt g z ∧
      (P z.1 → E≤z.1.2.2.1 → 0≤z.2 → (g z).2.1=z.1.2.1+z.2*y ∧ E≤(g z).2.2.1 ∧
        ∃ m, Nonempty (Stack (fit p (g z).2) m))) : False := by
  obtain ⟨T,hT,hg⟩ := Motion.duration hm
  let w (n : ℕ) := (x' n,h.v n)
  have ht : Tendsto w tail (𝓝 (x,h.u)) := hx.prodMk_nhds h.near
  apply h.obstruction hp (u:=fun n t => (g (w n,t)).2) hT hy
  filter_upwards [ht.eventually hg,ht.eventually hs,hP] with n hg hs hP
  refine ⟨hs,?_,fun t ht => (hg t ht).2 hP (h.members n).2.1 ht.1⟩
  exact fun t ht => ((hg t ht).1.snd.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

end Last
end Chambers.Ascend
