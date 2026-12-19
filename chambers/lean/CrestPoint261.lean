import CrestGap261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Crest
open FourCycles (Params Loop)
open Ascend.Basin (Area Patch code form)
open Chambers.Affine
variable {p:Params} {s z:Plane} {L:Loop p.field} {M:ℝ}
open Wheel Strand.March
variable {f:Coeff} {x:Plane} {G:Set Plane} {r:ℝ}

theorem small (h:Rotor f):∀ᶠ w:Coeff×Plane in 𝓝 (f,0),vel w.1 0=0 → w.2≠0 → 0<spin w.1 w.2:=by
  have hs : 0 < (jac f 0).1.2 := by simpa [initial,act,wedge] using h.rot (1,0) (by simp)
  have he : tr f 0 ^2 < 4*det f 0 := by
    by_contra! hn
    obtain ⟨v,hv,he⟩ := Collar.eigen hn
    exact (h.rot _ hv).ne' he
  let c:=fun w:Coeff×Plane=>(jac w.1 ((1/2:ℝ) • w.2)).1.2
  let t:=fun w:Coeff×Plane=>tr w.1 ((1/2:ℝ) • w.2)^2
  let d:=fun w:Coeff×Plane=>4*det w.1 ((1/2:ℝ) • w.2)
  have hc:Continuous c:=by unfold c jac;fun_prop
  have ht:Continuous t:=by unfold t tr;fun_prop
  have hd:Continuous d:=by unfold d det;fun_prop
  have hh:0<c (f,0):=by simpa [c] using hs
  have hg:t (f,0)<d (f,0):=by simpa [t,d] using he
  filter_upwards [hc.continuousAt.eventually_const_lt hh,ht.continuousAt.eventually_lt hd.continuousAt hg]
    with w hw hh hz hx
  have hf:Node.Focus (jac w.1 ((1/2:ℝ) • w.2)):=by rwa [Node.Focus,trace_jac,determinant_jac]
  have hu:vel w.1 w.2=act (jac w.1 ((1/2:ℝ) • w.2)) w.2:=by
    have h₀:=congrArg Prod.fst hz
    have h₁:=congrArg Prod.snd hz
    simp [vel,hom] at h₀ h₁
    apply Prod.ext <;>simp [vel,hom,act,jac,h₀,h₁] <;>ring
  rw [spin,hu];exact pos_of_mul_pos_right (hf.sign hx) hw.le

def rays (G:Set Plane):=(fun p:ℝ×Plane=>p.1 • p.2) '' (Icc 0 1 ×ˢ G)
theorem compact_rays (hc:IsCompact G):IsCompact (rays G):=(isCompact_Icc.prod hc).image (by fun_prop)
theorem sub_rays (h:Guard f G):closure (inner G)⊆rays G:=by
  apply closure_minimal _ (compact_rays h.finiteSize).isClosed
  intro p hp
  by_cases he : p=0
  · obtain ⟨s,hs,hq⟩ := h.point (p:=(1,0)) (by simp)
    exact ⟨(0,s • (1,0)),⟨by simp,hq.1⟩,by simp [he]⟩
  obtain ⟨s,hs,hq⟩ := h.point he
  have hh : 1 < s := lt_of_not_ge fun hn => hp s ⟨hs.le,hn⟩ hq.1
  exact ⟨(s⁻¹,s • p),⟨⟨(inv_pos.mpr hs).le,inv_le_one_of_one_le₀ hh.le⟩,hq.1⟩,
    inv_smul_smul₀ hs.ne' p⟩

end Chambers.Crest