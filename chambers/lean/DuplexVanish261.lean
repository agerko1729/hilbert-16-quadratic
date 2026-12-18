import DuplexBerth261
import NeutralCritical261

/-! Ordered coalescence on the marked section requires the
correct side of the intercept graph. No multiplicity bound
at a single sink contact is needed here. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Port
open Ascend.Motion (col col_reg)
open Two.Crest (time td mean)
variable {D : Plane → ℝ} {r t : ℝ}

theorem from_left (h : AnalyticAt ℝ D (r,t)) (hz : D (r,t)=0)
    (hd : 0<deriv (fun s => D (r,s)) t)
    (hl : ∀ᶠ x in 𝓝 r, x≤r → D (x,t)≤0)
    (hu : ∀ᶠ x in 𝓝 r, D (x,t)=0 → x=r) :
    ∀ᶠ a : ℝ × Plane in 𝓝 (r,r,t), a.2.2<t → a.1<a.2.1 → D (a.1,a.2.2)=0 → D a.2≠0 := by
  obtain ⟨J,he,hj,hj₀,hj'⟩ := Two.implicit h hz hd.ne'
  have hpos : ∀ᶠ z in 𝓝 (r,t),AnalyticAt ℝ D z ∧ 0<time D z :=
    h.eventually_analyticAt.and ((col_reg h _).continuousAt.eventually_mem (Ioi_mem_nhds (hd.trans_eq (td h).deriv)))
  obtain ⟨A,hA,B,hB,hv⟩ := mem_nhds_prod_iff.mp (hpos.and hj')
  have ha : ∀ᶠ x in 𝓝 r,x∈A ∧ (x≤r → D (x,t)≤0) ∧ AnalyticAt ℝ J x ∧ (deriv J x=0 → x=r) := by
    filter_upwards [hA,hl,hu,hj.eventually_analyticAt,hj₀,Unfold.critical hj] with x hx hl hu hh hi hk
    refine ⟨hx,hl,hh,fun hd => hu ?_⟩
    rwa [hk hd,he] at hi
  obtain ⟨a,b,hr,h₁⟩ := mem_nhds_iff_exists_Ioo_subset.mp ha
  obtain ⟨c,d,ht,h₂⟩ := mem_nhds_iff_exists_Ioo_subset.mp hB
  have H (x y : ℝ) (hx : x∈Ioo a b) (hy : y∈Ioo c d) :=
    hv (show (x,y)∈A ×ˢ B from ⟨(h₁ hx).1,h₂ hy⟩)
  filter_upwards [continuousAt_fst.eventually_mem (isOpen_Ioo.mem_nhds hr),
    continuousAt_snd.fst.eventually_mem (isOpen_Ioo.mem_nhds hr),
    continuousAt_snd.snd.eventually_mem (isOpen_Ioo.mem_nhds ht)] with z hx hy hs ht' hxy hz' hz''
  have h₃ : J z.1=J z.2.1 := ((H _ _ hx hs).2.mp hz').trans ((H _ _ hy hs).2.mp hz'').symm
  have hreg (u : ℝ) (hu : u∈Icc z.1 z.2.1) := (h₁ ⟨hx.1.trans_le hu.1,hu.2.trans_lt hy.2⟩).2.2.1
  obtain ⟨u,hu,h₄⟩ := mean (fun u hu => (hreg u hu).differentiableAt.hasDerivAt) le_rfl le_rfl hxy
  rw [h₃,sub_self] at h₄
  have h₅ := (h₁ ⟨hx.1.trans hu.1,hu.2.trans hy.2⟩).2.2.2
    ((mul_eq_zero.mp h₄.symm).resolve_left (sub_pos.mpr hxy).ne')
  have hn := (h₁ hx).2.1 (hu.1.le.trans_eq h₅)
  have hp (v : ℝ) (hv : v∈Icc z.2.2 t) := (H _ v hx ⟨hs.1.trans_le hv.1,hv.2.trans_lt ht.2⟩).1
  obtain ⟨v,hv,h₆⟩ := mean (f:=fun y => D (z.1,y)) (g:=fun y => time D (z.1,y))
    (fun v hv => td (hp v hv).1) le_rfl le_rfl ht'
  exact hn.not_gt (by rw [hz',sub_zero] at h₆;rw [h₆];exact mul_pos (sub_pos.mpr ht') (hp _ (Ioo_subset_Icc_self hv)).2)
end Chambers.Fence.Port