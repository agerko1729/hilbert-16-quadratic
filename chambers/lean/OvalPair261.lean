import OvalConnect261
import OvalEntry261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence
open Offset (Raw)
open Chambers.Affine (sizes)
variable {p : Raw} {m n : Plane}
theorem Ends.opposed_two (h : Ends p m n) (hf : p.make∈U) (hp : sizes p.make m=(2,2)) :
    Carries p m ∧ 0<tr p.make n := by
  have hn : sizes p.make n=(2,0) := by
    simpa using h.companion (a:=2) (b:=0) (by simpa using hp)
  have he : ¬Carries p n := by rw [carries_occ hf h.bot,Affine.occupied_iff,hn];simp
  have hm : Carries p m := by rw [carries_occ hf h.top,Affine.occupied_iff,hp];norm_num
  have ht := trace_ne_zero hf n h.bot h.dn
  exact ⟨hm,(lt_or_gt_of_ne ht).resolve_left (fun hv => he (h.forced_bottom hv))⟩

theorem Ends.strong_two (h : Ends p m n) (hf : p.make∈U) (hp : sizes p.make m=(2,2))
    (hb : p.B≠0) : tr p.make m<0 ∧ p.B<0 := by
  obtain ⟨hr,hn⟩ := h.opposed_two hf hp
  have ht : tr p.make m<0 := by
    rcases lt_or_gt_of_ne (trace_ne_zero hf m h.top h.dm) with ht|ht
    · exact ht
    have hs := h.strict hb ht hn.le
    rw [Tests.spec] at hs
    have hn := encard_le_one_iff_subsingleton.mpr (hs.subsingle h.high)
    rw [←Tests.spec] at hn
    change (sizes p.make m).2≤1 at hn
    rw [hp] at hn;norm_num at hn
  exact ⟨ht,(lt_or_gt_of_ne hb).resolve_right (fun hv => h.absent hv ht hn.le hr)⟩

open Chambers.Fence.Fact (Shape M)
theorem Fact.Shape.same_sizes (u : Shape) {b : ℝ} (h : u.F b∈U) :
    ∀ᶠ c in 𝓝 b, u.F c∈U ∧ sizes (u.F c) M=sizes (u.F b) M := by
  have hc : Continuous u.F := u.cont
  have hv : Tendsto (fun c => (u.F c,M)) (𝓝 b) (𝓝 (u.F b,M)) := (hc.tendsto b).prodMk_nhds tendsto_const_nhds
  filter_upwards [(hc.tendsto b).eventually (open_U.mem_nhds h),hv.eventually (Capture.mark_constant h (u.top b))]
    with c hc hv using ⟨hc,hv (u.top c)⟩

theorem Ends.two_only (h : Ends p m n) (hf : p.make∈U) (hp : sizes p.make m=(2,2)) :
    tr p.make m<0 ∧ p.B<0 := by
  apply h.strong_two hf hp
  intro hb
  obtain ⟨u,b,a,hu,hg,_,hv,hj,hs,_⟩ := Fact.standardize h hf
  rw [hb,mul_zero] at hv
  subst b
  have hk : ∀ᶠ b in 𝓝 (0:ℝ), b^2<u.width :=
    (continuousAt_id.pow 2).eventually_lt continuousAt_const hg
  obtain ⟨b,hb,hk,hr,hs'⟩ :=
    ((show ∀ᶠ b in 𝓝[>] (0:ℝ),0<b from self_mem_nhdsWithin).and
      ((hk.and (u.same_sizes hj.target_mem)).filter_mono nhdsWithin_le_nhds)).exists
  have hv := (hu.ends hk).strong_two hr (hs'.trans (hs.symm.trans hp)) hb.ne'
  exact hb.not_gt hv.2
end Chambers.Fence
