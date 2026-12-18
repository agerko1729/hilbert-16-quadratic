import BinestNear261
import BinestFront261

/-! A compact path in the enlarged sector with regular
endpoints lifts to the discriminant complement. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Binest
open Chambers.Affine Data

abbrev S := Data × ℝ
def slab : Set S := {v | v.1.Band v.2}
def lift (d : ℝ) (v : S) : S := (v.1,v.2+d*v.1.slope)
def send (v : S) := v.1.F v.2
theorem lift_zero (x : S) : lift 0 x = x := by simp [lift]
theorem lift_cont : Continuous (fun v : ℝ × S => lift v.1 v.2) := by unfold lift;fun_prop
theorem send_cont : Continuous send := continuous_F
theorem lift_strict {v : S} (hv : v ∈ slab) {d : ℝ} (hd : 0 < d) :
    (lift d v).1.strict (lift d v).2 := by
  have hp := mul_pos hd (sq_pos_of_ne_zero hv.valid.slope_ne)
  obtain ⟨hl,hr⟩ := hv.order
  unfold strict lift;dsimp only
  constructor <;> linarith only [hp,hl,hr]

theorem lift_local (x : S) (hx : x ∈ slab) :
    ∀ᶠ v in 𝓝 ((0:ℝ),x), v.2 ∈ slab → 0 < v.1 → lift v.1 v.2 ∈ slab := by
  have he := lift_cont.tendsto (0,x)
  change Tendsto _ _ (𝓝 (lift 0 x)) at he
  rw [lift_zero] at he
  filter_upwards [he.eventually hx.near] with v hv h d
  exact hv (lift_strict h d)

theorem lift_path {x y : S} (h : JoinedIn slab x y) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), JoinedIn U (send (lift d x)) (send (lift d y)) := by
  obtain ⟨γ,hγ⟩ := h
  have he : ∀ᶠ d in 𝓝 (0:ℝ), ∀ v ∈ range γ, v ∈ slab → 0 < d → lift d v ∈ slab := by
    apply (isCompact_range γ.continuous).eventually_forall_of_forall_eventually
    rintro _ ⟨t,rfl⟩
    exact lift_local _ (hγ t)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with d hd hp
  have hg : Continuous (fun v : S => send (lift d v)) :=
    send_cont.comp (lift_cont.comp (continuous_const.prodMk continuous_id))
  refine ⟨γ.map hg,fun t => ?_⟩
  exact (hd _ (mem_range_self t) (hγ t) hp).full (lift_strict (hγ t) hp)

theorem lift_attach (x : S) (hx : send x ∈ U) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), JoinedIn U (send x) (send (lift d x)) := by
  have he : Continuous (fun d : ℝ => send (lift d x)) :=
    send_cont.comp (lift_cont.comp (continuous_id.prodMk continuous_const))
  have hu := (he.tendsto 0).eventually (open_U.mem_nhds (show send (lift 0 x) ∈ U by rwa [lift_zero]))
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp hu
  filter_upwards [(gt_mem_nhds hr).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with d hd hp
  have hg : Continuous (fun t : ℝ => send (lift (t*d) x)) := he.comp (continuous_id.mul continuous_const)
  apply JoinedIn.ofLine hg.continuousOn (by simp [lift_zero]) (by simp)
  rintro _ ⟨t,ht,rfl⟩
  apply hh
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg ht.1 hp.le)]
  exact lt_of_le_of_lt (mul_le_of_le_one_left hp.le ht.2) hd

theorem strong_path {x y : S} (h : JoinedIn slab x y) (hx : send x ∈ U) (hy : send y ∈ U) :
    JoinedIn U (send x) (send y) := by
  obtain ⟨_,h₀,h₁,h₂⟩ := ((lift_attach x hx).and ((lift_path h).and (lift_attach y hy))).exists
  exact (h₀.trans h₁).trans h₂.symm

namespace Data
variable {w : Data} {s t : ℝ}
theorem Band.trace_path (h : w.Band t) (ho : 0 ≤ w.slope*(t-s))
    (ha : 0 ≤ w.slope*(s-w.left)) (hb : 0 ≤ w.slope*(s-w.right)) :
    JoinedIn slab (w,t) (w,s) := by
  have hc : Continuous (fun v : ℝ => (w,t-v*(t-s))) := by fun_prop
  apply JoinedIn.ofLine hc.continuousOn (by simp) (by simp)
  rintro _ ⟨v,hv,rfl⟩
  have he := mul_nonneg (sub_nonneg.mpr hv.2) ho
  change w.Band (t-v*(t-s))
  apply h.retreat
  · linarith only [mul_nonneg hv.1 ho]
  · linarith only [he,ha]
  linarith only [he,hb]

theorem Band.first (h : w.Band t) :
    (w.Band w.left ∧ JoinedIn slab (w,t) (w,w.left)) ∨
    (w.Band w.right ∧ JoinedIn slab (w,t) (w,w.right)) := by
  rcases le_total 0 (w.slope*(w.left-w.right)) with he|he
  · exact .inl ⟨h.retreat h.order.1 (by simp) he,h.trace_path h.order.1 (by simp) he⟩
  have hh : 0 ≤ w.slope*(w.right-w.left) := by linarith only [he]
  exact .inr ⟨h.retreat h.order.2 hh (by simp),h.trace_path h.order.2 hh (by simp)⟩
end Data
end Chambers.Binest
