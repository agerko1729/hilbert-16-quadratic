import AscendDaleRegion261
import AscendDaleFuture261

/-! Regular forward limit trajectories oscillate across the
marked ordinate. No global planar completeness is assumed. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles (Params)
open Bautin (model)
open Bautin.Sky (Flight)
open Bautin.Sky.Flight (future)
variable {p : Params} {m : Plane} {z : ℝ → Space}

theorem omega_future : Limit.omega z⊆future z := by
  apply Wheel.omega_sub isClosed_closure
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact subset_closure ⟨t,ht,rfl⟩

theorem Dale.extrema (h : Dale p m) {u : Flight p} (hz : Trajectory (model p) z)
    (hp : future z⊆u.inside) (he : ∀ v∈future z, affine v≠m) {s : ℝ} (hs : s≠0) :
    ∃ v∈Limit.omega z, 0<s*p.R (affine v).2 := by
  let S := Limit.omega z
  have hsol := hz.solution
  have hc : IsCompact S := disk_compact.of_isClosed_subset isClosed_setOfPred_clusterPt
    (fun _ hv => Limit.in_disk hsol hv)
  have hS : S.Nonempty := by
    obtain ⟨w,_,hw⟩ := disk_compact.exists_mapClusterPt_of_frequently (l:=atTop)
      (Eventually.of_forall hsol.mem).frequently
    exact ⟨w,hw⟩
  have hcont : ContinuousOn (fun v => s*(affine v).2) S := fun v hv =>
    (continuousAt_const.mul (Wheel.chart_cont (hp (omega_future hv)).1).snd).continuousWithinAt
  obtain ⟨v,hv,hmin⟩ := hc.exists_isMinOn hS hcont
  obtain ⟨a,ha,ha₀,ha'⟩ := Limit.travels hsol hv
  let b := a
  have hb : Solution (model p) b := ha
  have hb' : ∀ t, b t∈future z := fun t => omega_future (ha' _)
  have h₀ : b 0=v := by simpa [b] using ha₀
  have hW : ∀ t, 0<(b t).2 := fun t => (hp (hb' t)).1
  have hy := (hp (hb' 0)).2.1
  have hm : vel (model p) (affine (b 0))≠0 := by
    intro hm
    exact he _ (hb' 0) (h.unique _ hy ((evalu _ _).trans hm))
  have hh := hb.trajectory (s:=0) (fun e => hm (finite_zero (hW _).ne' e).2)
  refine ⟨v,hv,?_⟩
  rw [←h₀]
  exact extremal_force hh hW hm hy hs (fun t => by rw [h₀];exact hmin (ha' _))

theorem Dale.swing (h : Dale p m) {u : Flight p} (hz : Trajectory (model p) z)
    (hp : future z⊆u.inside) (he : ∀ v∈future z, affine v≠m) :
    ∃ a b, a<b ∧ 0<a ∧ (affine (z a)).2<m.2 ∧ m.2<(affine (z b)).2 := by
  obtain ⟨v,hv,h₁⟩ := h.extrema hz hp he (s:=1) one_ne_zero
  obtain ⟨w,hw,h₂⟩ := h.extrema hz hp he (s:= -1) (by norm_num)
  have hu := hp (omega_future hv)
  have ht := hp (omega_future hw)
  rw [one_mul,(h.sign_R hu.2.1).1] at h₁
  rw [neg_one_mul,neg_pos,(h.sign_R ht.2.1).2] at h₂
  obtain ⟨a,ha,hA⟩ := Limit.visit hv ((Wheel.chart_cont hu.1).snd.eventually_mem (Iio_mem_nhds h₁)) 0
  obtain ⟨b,hb,hB⟩ := Limit.visit hw ((Wheel.chart_cont ht.1).snd.eventually_mem (Ioi_mem_nhds h₂)) a
  exact ⟨a,b,hb,ha,hA,hB⟩

end Chambers.Ascend
