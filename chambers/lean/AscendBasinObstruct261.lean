import AscendBasinSafe261

/-! A uniform moving family of three-return
fields would contradict minimality. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles (Params)
open Bautin (model)
variable {p : Params} {m : Plane} {L I J R E : ℝ}
def Win (p : Params) := model p∈U ∧ Area p ∧ ∃ m, p.field.trace m<0 ∧ Nonempty (Stack p m)

theorem Waves.win (w : Waves p m L I J R) (h : Index p) (ha : 0<p.A) (hb : 0≤p.β) (hc : Clear p) :
    Win p := by
  obtain ⟨hu,hv,hw⟩ := w.safe h ha hb hc
  exact ⟨hu,hv,m,w.sink,hw⟩

def floor (p : Params) := -|(1-2*p.q)*p.C| * (1+p.A)
theorem Peak.Y_second (h : Peak p E) (he : E≤floor p) (hh : h.u.2.1=E) :
    0≤(Y h.chart).2.2.1 := by
  have hr : 2*h.chart.q-1≤0 := by
    have hi : h.chart.q<1/3 := h.range.high
    linarith only [hi]
  simp only [Y,max_eq_right hr,zero_mul,zero_div,add_zero,Params.direction]
  change 0≤(1-2*p.q)*p.C-h.u.2.1/(1+h.u.1)
  have ha : 0<1+h.u.1 := add_pos zero_lt_one h.range.pos
  rw [sub_nonneg,div_le_iff₀ ha,hh]
  refine he.trans ((mul_le_mul_of_nonpos_left (add_le_add_right h.initial 1) (neg_nonpos.mpr (abs_nonneg _))).trans ?_)
  exact mul_le_mul_of_nonneg_right (neg_abs_le _) ha.le

namespace Peak
variable (h : Peak p E)
include h

theorem barrier_gain (he : E≤floor p) {x : ℝ} {g : Point × ℝ → Point}
    (hc : ContinuousAt g ((x,h.u),0)) (ho : g ((x,h.u),0)=(x,h.u))
    (hv : ∀ z, (g z).2.2.1=z.1.2.2.1+z.2*(Y h.chart).2.2.1) :
    ∀ᶠ z in 𝓝 ((x,h.u),(0:ℝ)), E≤z.1.2.2.1 → 0≤z.2 → E≤(g z).2.2.1 := by
  rcases h.barrier.eq_or_lt with e|e
  · apply Eventually.of_forall
    intro z hz h'
    rw [hv]
    exact hz.trans (le_add_of_nonneg_right (mul_nonneg h' (h.Y_second he e.symm)))
  have hh : E<(g ((x,h.u),0)).2.2.1 := by rw [ho];exact e
  exact (hc.snd.snd.fst.eventually_mem (Ioi_mem_nhds hh)).mono (fun _ hz _ _ => hz.le)

theorem obstruction {u : ℕ → ℝ → Base} {T y : ℝ} (ht : 0<T) (hy : y<0)
    (hv : ∀ᶠ n in (tail:Filter ℕ), u n 0=h.v n ∧ ContinuousOn (u n) (Icc 0 T) ∧
        ∀ t∈Icc 0 T, (u n t).1=(h.v n).1+t*y ∧ E≤(u n t).2.1 ∧
          Win (fit p (u n t))) : False := by
  have hg : h.u.1<h.u.1-T*y := by linarith only [mul_neg_of_pos_of_neg ht hy]
  obtain ⟨n,⟨h₀,hc,hs⟩,hn⟩ := (hv.and (h.near.fst_nhds.eventually (Iio_mem_nhds hg))).exists
  let F := fun t => model (fit p (u n t))
  have hu : ∀ t∈Icc 0 T, F t∈U := fun t ht => (hs t ht).2.2.1
  have hf : ContinuousOn F (Icc 0 T) := (fit_cont p).comp_continuousOn hc
  have hj : JoinedIn U (F 0) (F T) := by
    have hb := ((convex_Icc (0:ℝ) T).isPathConnected ⟨0,le_rfl,ht.le⟩).image' hf
    exact (hb.joinedIn _ (mem_image_of_mem _ ⟨le_rfl,ht.le⟩) _ (mem_image_of_mem _ ⟨ht.le,le_rfl⟩)).mono
      (image_subset_iff.mpr hu)
  have ha : (u n T).1<h.u.1 := by
    rw [(hs T ⟨ht.le,le_rfl⟩).1]
    exact lt_sub_iff_add_lt.mp hn
  have he : F 0=model (fit p (h.v n)) := by simp [F,h₀]
  rw [he] at hj
  have hx : u n T∈hill p E :=
    ⟨ha.le.trans h.initial,(hs T ⟨ht.le,le_rfl⟩).2.1,(h.members n).2.2.1.trans hj,(hs T ⟨ht.le,le_rfl⟩).2.2.2⟩
  exact ha.not_ge (h.least _ hx)

theorem motion {x : ℝ} {P : Point → Prop} {g : Point × ℝ → Point} {y : ℝ}
    {x' : ℕ → ℝ} (hx : Tendsto x' tail (𝓝 x))
    (hy : y<0) (hP : ∀ᶠ n in (tail:Filter ℕ), P (x' n,h.v n))
    (hs : ∀ᶠ w in 𝓝 (x,h.u), (g (w,0)).2=w.2)
    (hm : ∀ᶠ z in 𝓝 ((x,h.u),(0:ℝ)), ContinuousAt g z ∧
      (P z.1 → E≤z.1.2.2.1 → 0≤z.2 → (g z).2.1=z.1.2.1+z.2*y ∧ E≤(g z).2.2.1 ∧
        Win (fit p (g z).2))) : False := by
  obtain ⟨T,hT,hg⟩ := Motion.duration hm
  let w (n : ℕ) := (x' n,h.v n)
  have ht : Tendsto w tail (𝓝 (x,h.u)) := hx.prodMk_nhds h.near
  apply h.obstruction (u:=fun n t => (g (w n,t)).2) hT hy
  filter_upwards [ht.eventually hg,ht.eventually hs,hP] with n hg hs hP
  refine ⟨hs,?_,fun t ht => (hg t ht).2 hP (h.members n).2.1 ht.1⟩
  exact fun t ht => ((hg t ht).1.snd.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

end Peak
end Chambers.Ascend.Basin
