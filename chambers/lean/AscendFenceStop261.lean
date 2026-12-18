import AscendWideStays261
import AscendFenceRobust261

/-! On approaching a greatest ordinate from a four-cycle
chamber one cannot keep the upper stack while raising e
and lowering j by a fixed amount. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles (Params)
open Bautin (model)
open Bautin.Sky (Beyond)
variable {p : Params} {m : Plane} {E : ℝ}

def tiltTo (v w : Base) : Prop := w.1=v.1 ∧ v.2.1<w.2.1 ∧ w.2.2<v.2.2

def Full (p : Params) (v : Base) :=
  0≤(fit p v).β ∧ ∃ a, Nonempty (Stack (fit p v) a)

namespace WideLast
variable (h : WideLast p E) (hp : LargerSide p) (hd : h.Dual)
include h hp hd

theorem protect_shift (n : ℕ) {v : Base} (ht : tiltTo (h.v n) v) (hv : Full p v) :
    model (fit p v)∈U := by
  obtain ⟨ha,he,hj⟩ := ht
  obtain ⟨hb,m,⟨s⟩⟩ := hv
  have hm := h.mirror n hp
  have hw := larger_fit hp (u:=v) (show 0<v.1 by rw [ha];exact hm.pos)
  have hB : Beyond (fit p (h.v n)).flipped (fit p v).flipped :=
    Beyond.mirror ha.symm hm.pos rfl rfl he.le hj.le (.inl he)
  exact s.full_regular hw hb (fun hc =>
    (h.nests n).protect hm (h.beta n) (hd n) hB (s.only_back hw hb hc))

theorem protect_last {v : Base} (ht : tiltTo h.u v) (hv : Full p v) : model (fit p v)∈U := by
  obtain ⟨ha,he,hj⟩ := ht
  obtain ⟨hb,m,⟨s⟩⟩ := hv
  have hw := larger_fit hp (u:=v) (show 0<v.1 by rw [ha];exact h.range.pos)
  exact s.full_regular hw hb (fun hc => h.protect hp hd ha he hj (s.only_back hw hb hc))

theorem tilt_stop {r : ℕ → ℝ → Base} {T : ℝ} (hT : 0<T) {v : Base}
    (ht : tiltTo h.u v) (hf : Full p v)
    (hr : Tendsto (fun n => r n T) tail (𝓝 v))
    (hs : ∀ᶠ n in (tail:Filter ℕ), r n 0=h.v n ∧ ContinuousOn (r n) (Icc 0 T) ∧
      ∀ t∈Ioc 0 T, tiltTo (h.v n) (r n t) ∧ Full p (r n t)) : False := by
  have hU := h.protect_last hp hd ht hf
  have hv := ((fit_cont p).continuousAt.tendsto.comp hr).eventually (Duet.Hyper.near_join hU)
  obtain ⟨n,⟨h₀,hc,hm⟩,hj⟩ := (hs.and hv).exists
  let F (t : ℝ) := model (fit p (r n t))
  have he : F 0=model (fit p (h.v n)) := by simp [F,h₀]
  have hu : ∀ t∈Icc 0 T, F t∈U := by
    intro t htc
    rcases htc.1.eq_or_lt with e|e
    · rw [←e,he];exact (h.members n).2.2.1.target_mem
    obtain ⟨ha,hb⟩ := hm t ⟨e,htc.2⟩
    exact h.protect_shift hp hd n ha hb
  have hc' : ContinuousOn F (Icc 0 T) := (fit_cont p).comp_continuousOn hc
  have hy : JoinedIn U (F 0) (F T) := by
    have hb := ((convex_Icc (0:ℝ) T).isPathConnected ⟨0,le_rfl,hT.le⟩).image' hc'
    exact (hb.joinedIn _ (mem_image_of_mem _ ⟨le_rfl,hT.le⟩) _ (mem_image_of_mem _ ⟨hT.le,le_rfl⟩)).mono
      (image_subset_iff.mpr hu)
  rw [he] at hy
  have hz : v∈wideEligible p E :=
    ⟨h.initial.trans_eq ht.1.symm,h.barrier.trans ht.2.1.le,
      (h.members n).2.2.1.trans (hy.trans hj.symm),hf⟩
  exact (h.strict hp hz).ne ht.1

theorem tilt_step {L : Type*} [NormedAddCommGroup L] {x : L} {a : ℕ → L} {f : L × ℝ → Base}
    {P : L → Prop} (ha : Tendsto a tail (𝓝 x)) (h₀ : f (x,0)=h.u)
    (ha' : ∀ᶠ n in (tail:Filter ℕ), f (a n,0)=h.v n ∧ P (a n)) (hx : P x)
    (hf : ∀ᶠ z in 𝓝 (x,(0:ℝ)), ContinuousAt f z ∧
      (P z.1 → 0<z.2 → tiltTo (f (z.1,0)) (f z) ∧ Full p (f z))) : False := by
  obtain ⟨T,hT,hf⟩ := Motion.duration hf
  obtain ⟨hcon,hf'⟩ := hf.self_of_nhds T ⟨hT.le,le_rfl⟩
  obtain ⟨ht,hs⟩ := hf' hx hT
  rw [h₀] at ht
  apply h.tilt_stop hp hd (r:=fun n t => f (a n,t)) hT ht hs
    (hcon.tendsto.comp (ha.prodMk_nhds tendsto_const_nhds))
  filter_upwards [ha.eventually hf,ha'] with n hn hv
  refine ⟨hv.1,fun t ht => ((hn t ht).1.comp
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt,?_⟩
  intro t ht
  rw [←hv.1]
  exact (hn t ⟨ht.1.le,ht.2⟩).2 hv.2 ht.1

theorem no_stack (a : Plane) : ¬Nonempty (Stack h.chart a) := by
  rintro ⟨s⟩
  let f (z : Base × ℝ) := (z.1.1,z.1.2.1+z.2,z.1.2.2-z.2)
  have hcont : Continuous f := by unfold f;fun_prop
  have h₀ (v : Base) : f (v,0)=v := by simp [f]
  apply h.tilt_step hp hd (P:=fun _ => True) h.near (h₀ h.u)
    (Eventually.of_forall fun n => ⟨h₀ _,trivial⟩) trivial
  have hf : ∀ᶠ v in 𝓝 h.u, Full p v := s.open_wide h.range h.box.beta.le
  rw [←h₀ h.u] at hf
  filter_upwards [hcont.continuousAt.eventually hf] with z hs
  refine ⟨hcont.continuousAt,fun _ ht => ⟨?_,hs⟩⟩
  rw [h₀]
  exact ⟨rfl,lt_add_of_pos_right _ ht,sub_lt_self _ ht⟩

end WideLast
end Chambers.Ascend
