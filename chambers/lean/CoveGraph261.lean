import CoveStrip261
import StrandRefAffineNoLoop261

/-! Invert a strictly monotone coordinate.
    One exceptional time, corresponding to
    the saddle, is removable. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Cove
open FourCycles
variable {v:Site} {m:Plane} {p:Params} {z:ℝ}
namespace Graph
variable {x y:ℝ→ℝ} {l s t ρ k:ℝ} {S:Set ℝ}
def step (ρ k:ℝ) (x y:ℝ→ℝ) (t d:ℝ):=
    HasDerivAt x d t ∧ HasDerivAt (ChamberAffineSmall.H ρ ∘ y) ((k-Real.exp (x t)-ChamberAffineSmall.P ρ (y t))*d) t
def graph (ρ k s t:ℝ) (S:Set ℝ):=∃ u,ChamberAffineNoLoop.Leg ρ s t k u ∧ MapsTo u (Ioo s t) S
theorem draw (hr:0<ρ) (ht:s∈Ioo l t)
    (hx:ContinuousOn x (Icc l t)) (hy:ContinuousOn y (Icc l t))
    (h₁:y l=0) (h₂:y t=0) (hc: -ρ<y s) (hs:MapsTo y (Ioo l t) S)
    (hd:∀ u∈Ioo l t,u≠s → ∃d>0,step ρ k x y u d):
    x l<x t ∧ graph ρ k (x l) (x t) S:=by
  have h₀:=ht.1.trans ht.2
  have hi:StrictMonoOn x (Icc l s):=by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (hx.mono (Icc_subset_Icc_right ht.2.le))
    intro u hu;rw [interior_Icc] at hu
    obtain ⟨_,hh,hx,_⟩:=hd u ⟨hu.1,hu.2.trans ht.2⟩ hu.2.ne
    rwa [hx.deriv]
  have hj:StrictMonoOn x (Icc s t):=by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (hx.mono (Icc_subset_Icc_left ht.1.le))
    intro u hu;rw [interior_Icc] at hu
    obtain ⟨_,hh,hx,_⟩:=hd u ⟨ht.1.trans hu.1,hu.2⟩ hu.1.ne'
    rwa [hx.deriv]
  have hm:StrictMonoOn x (Icc l t):=by
    intro u hu v hv he
    rcases le_or_gt v s with h|h
    · exact hi ⟨hu.1,he.le.trans h⟩ ⟨hv.1,h⟩ he
    rcases le_or_gt s u with h'|h'
    · exact hj ⟨h',hu.2⟩ ⟨h.le,hv.2⟩ he
    exact (hi ⟨hu.1,h'.le⟩ ⟨ht.1.le,le_rfl⟩ h').trans (hj ⟨le_rfl,ht.2.le⟩ ⟨h.le,hv.2⟩ h)
  let f:=invFunOn x (Icc l t)
  have hg:SurjOn x (Icc l t) (Icc (x l) (x t)):=intermediate_value_Icc h₀.le hx
  have hf:ContinuousOn f (Icc (x l) (x t)):=Saddle.continuous_inverse isCompact_Icc hx
    hg.mapsTo_invFunOn hm.injOn.leftInvOn_invFunOn hg.rightInvOn_invFunOn
  have hg' (u) (hu:u∈Ioo (x l) (x t)):f u∈Ioo l t:=by
    have he:x (f u)=u:=hg.rightInvOn_invFunOn (Ioo_subset_Icc_self hu)
    have hh:f u∈Icc l t:=hg.mapsTo_invFunOn (Ioo_subset_Icc_self hu)
    exact ⟨hh.1.lt_of_ne (fun e=>hu.1.ne (e.symm ▸ he)),hh.2.lt_of_ne (fun e=>hu.2.ne' (e ▸ he))⟩
  have hl:l∈Icc l t:=left_mem_Icc.mpr h₀.le
  have hu:t∈Icc l t:=right_mem_Icc.mpr h₀.le
  have hc':s∈Icc l t:=Ioo_subset_Icc_self ht
  have hh {a:ℝ} (ha:a∈Icc l t):f (x a)=a:=hm.injOn.leftInvOn_invFunOn ha
  have hw:x s∈Ioo (x l) (x t):=⟨hm hl hc' ht.1,hm hc' hu ht.2⟩
  refine ⟨hm hl hu h₀,y ∘ f,?_,fun _ h=>hs (hg' _ h)⟩
  apply ChamberAffineNoLoop.through hr hw (by simpa only [comp_apply,hh hc'] using hc)
    (hy.comp hf hg.mapsTo_invFunOn) (by simp [hh hl,h₁,ChamberAffineSmall.H]) (by simp [hh hu,h₂,ChamberAffineSmall.H])
  intro u hu hn
  have he:x (f u)=u:=hg.rightInvOn_invFunOn (Ioo_subset_Icc_self hu)
  obtain ⟨d,hd',hp,hq⟩:=hd _ (hg' _ hu) (fun e=>hn (by rw [←he,e]))
  have hk:Icc (x l) (x t)∈𝓝 u:=Icc_mem_nhds hu.1 hu.2
  have hb:HasDerivAt f d⁻¹ u:=by
    apply HasDerivAt.of_local_left_inverse (hf.continuousAt hk) hp hd'.ne'
    filter_upwards [hk] with w hw using hg.rightInvOn_invFunOn hw
  refine (hq.comp u hb).congr_deriv ?_
  rw [he,mul_assoc,mul_inv_cancel₀ hd'.ne',mul_one];rfl
end Graph
end Chambers.Sct.Jump.Shoal.Cove
