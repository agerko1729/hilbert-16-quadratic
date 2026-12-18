import AscendFlatDrop261
import AscendDualCorner261

/-! A shear followed by a much smaller positive
margin step stays in the parameter comparison cone. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.FlatSheet
open FourCycles (Params)
open Bautin (model)
variable {p : Params} {E T : ℝ} (h : WideLast p E)

def after (T : ℝ) (v : Base) (t : ℝ) := dropJ (slide v T) (-t)

@[simp] theorem after_zero (T : ℝ) (v : Base) : after T v 0=slide v T := by simp [after]

theorem after_margin (T : ℝ) (p : Params) (v : Base) (t : ℝ) :
    height p (after T v t)=height p v+t := by
  unfold height after dropJ slide ceiling
  ring

theorem after_cont (T : ℝ) : Continuous (fun z : Base × ℝ => after T z.1 z.2) := by
  unfold after dropJ slide;fun_prop

def way (T : ℝ) (v : Base) (t : ℝ) := after (min t T) v (max (t-T) 0)

theorem way_left {t : ℝ} (v : Base) (ht : t≤T) : way T v t=slide v t := by
  rw [way,min_eq_left ht,max_eq_right (sub_nonpos.mpr ht),after_zero]

theorem way_right {t : ℝ} (v : Base) (ht : T≤t) : way T v t=after T v (t-T) := by
  rw [way,min_eq_right ht,max_eq_left (sub_nonneg.mpr ht)]

theorem way_cont (T : ℝ) (v : Base) : Continuous (way T v) := by
  unfold way after slide dropJ;fun_prop

theorem stop (hp : LargerSide p) (hd : h.Dual) (hT : 0<T)
    (h₀ : 0≤height p h.u)
    (hs : ∀ᶠ n in (WideLast.tail:Filter ℕ), ∀ t∈Ioc 0 T, Full p (slide (h.v n) t))
    (hh : ∀ᶠ v in 𝓝 (slide h.u T), 0<height p v → Full p v) : False := by
  have hA : 0<h.u.1 := h.range.pos
  have ho : ∀ᶠ z in 𝓝 (h.u,(0:ℝ)), tiltTo z.1 (after T z.1 z.2) ∧
      (0≤height p z.1 → 0<z.2 → Full p (after T z.1 z.2)) := by
    have he : Tendsto (fun z : Base × ℝ => after T z.1 z.2) (𝓝 (h.u,0)) (𝓝 (slide h.u T)) := by
      simpa using (after_cont T).tendsto (h.u,0)
    have hg : Continuous (fun z : Base × ℝ => z.1.1*T-z.2) := by fun_prop
    filter_upwards [he.eventually hh,hg.continuousAt.eventually_mem
      (Ioi_mem_nhds (show 0<h.u.1*T-0 from sub_pos.mpr (mul_pos hA hT)))] with z hs hv
    refine ⟨⟨rfl,lt_add_of_pos_right _ hT,?_⟩,fun hx ht => hs ?_⟩
    · change 0<z.1.1*T-z.2 at hv
      change z.1.2.2-z.1.1*T- -z.2<_
      linarith only [hv]
    rw [after_margin]
    exact add_pos_of_nonneg_of_pos hx ht
  obtain ⟨D,hD,ho⟩ := Motion.duration ho
  obtain ⟨ht,hv⟩ := ho.self_of_nhds D ⟨hD.le,le_rfl⟩
  have he (v : Base) : way T v (T+D)=after T v D := by
    rw [way_right v (le_add_of_nonneg_right hD.le),add_sub_cancel_left]
  apply h.tilt_stop hp hd (r:=fun n => way T (h.v n)) (add_pos hT hD) ht (hv h₀ hD)
  · simp_rw [he]
    exact (after_cont T).continuousAt.tendsto.comp (h.near.prodMk_nhds tendsto_const_nhds)
  filter_upwards [hs,h.near.eventually ho] with n hs hg
  refine ⟨by rw [way_left _ hT.le,slide_zero],(way_cont _ _).continuousOn,?_⟩
  intro t ht
  have hm := h.mirror n hp
  rcases le_or_gt t T with hh|hh
  · rw [way_left _ hh]
    exact ⟨slide_tilt _ t hm.pos ht.1,hs t ⟨ht.1,hh⟩⟩
  rw [way_right _ hh.le]
  have hx := ((wide_alpha hm).mp ((h.nests n).larger_source hm).2).le
  obtain ⟨ha,hb⟩ := hg (t-T) ⟨sub_nonneg.mpr hh.le,by linarith only [ht.2]⟩
  exact ⟨ha,hb hx (sub_pos.mpr hh)⟩

end Chambers.Ascend.FlatSheet