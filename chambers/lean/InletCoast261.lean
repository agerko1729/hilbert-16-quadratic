import InletProw261
import InletLand261

/-! Every supported return with positive upper active trace
    projects onto the connected upper weak region. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable {a:Sheet} {c i:ℝ}
namespace High
variable (h:High (a,t))
include h
theorem cross (hf:a.Carries f) (hw:Warm (a,t)) (hi:1< i) (hs:a.Sea c i) (hz:a.wk i=0)
    (ht:a.σ t≤a.atTrace a.v t) (he:a.Depth c (a.σ t)):Ridge f:=by
  have hv:=hs.2.2.1
  let F:=a.safeW c i t
  let r:=i-1
  have hr:0≤r:=sub_nonneg.mpr hi.le
  have hc:Continuous F:=a.csafe c i t hi hv
  have h₀:F 0=(a,t):=a.originW c i t hi hv
  have h₁:F r=a.passW c t i:=by
    rw [show F r=a.passW c t (1+r) from a.adjustedW c i t hv ⟨hr,le_rfl⟩]
    congr 1;unfold r;ring
  have hk (s:ℝ) (hx:s∈Icc 0 r):High (F s):=by
    have hj:1+s∈Icc 1 i:=by unfold r at hx;constructor <;>linarith only [hx.1,hx.2]
    rw [show F s=_ from a.adjustedW c i t hv hx]
    exact h.pass hv hs.1 hj (hs.below h.wave hz hj) ht
  have hm (s:ℝ) (hx:s∈Icc 0 r):Warm (F s):=by
    have hi:Warm (F 0):=by rw [h₀];exact hw
    refine hi.ride hc hx.1 (fun t ht=>(hk _ ⟨ht.1,ht.2.trans hx.2⟩).hot) ?_
    intro u hu hw
    have hv':u∈Icc 0 r:=⟨hu.1,hu.2.trans hx.2⟩
    exact he.go h.wave hv hs.1 hv' (hk _ hv').wave hw.1
  have hp:∀x∈(fun s=>(F s).1) '' Icc 0 r,x.Supported:=by
    rintro _ ⟨s,hs,rfl⟩;exact (hk _ hs).support (hm _ hs)
  have hg:(F r).1.Carries f:=hf.transfer (isPreconnected_Icc.image _ hc.fst.continuousOn) hp
    ⟨0,⟨le_rfl,hr⟩,congrArg Prod.fst h₀⟩ ⟨r,⟨hr,le_rfl⟩,rfl⟩
  have hh:High (F r):=hk _ ⟨hr,le_rfl⟩
  have hw:Warm (F r):=hm _ ⟨hr,le_rfl⟩
  rw [h₁] at hg hh hw
  have hu:0≤(a.turnW i).σ 0:=by rw [a.weakW (one_pos.trans hi),hz,zero_div]
  exact High.easy hh hg hw hu
theorem coast (hf:a.Carries f) (hw:Warm (a,t)):Ridge f:=by
  rcases le_or_gt 0 (a.σ 0) with hs|hs
  · exact h.easy hf hw hs
  obtain ⟨c,i,δ,hi,hc,hh,hd,hD⟩:=h.wave.depth hs
  have ha:0<a.σ t:=h.2.2.2.1
  have ht:0<a.atTrace a.v t:=h.2.2.2.2
  obtain ⟨u,hu,hv⟩:=exists_between (lt_min ha (lt_min ht hd))
  obtain ⟨he,hv⟩:=lt_min_iff.mp hv
  obtain ⟨hv,hδ⟩:=lt_min_iff.mp hv
  let r:=(a.σ t-u)/a.speedV
  have hr:0<r:=div_pos (sub_pos.mpr he) h.ascV
  have hR:r*a.speedV=a.σ t-u:=div_mul_cancel₀ _ h.ascV.ne'
  have hU:r*a.speedV<min t (a.σ t):=by rw [hR];unfold σ at *;apply lt_min <;>linarith only [hs,hu]
  obtain ⟨hf,hw⟩:=h.move hf hw hr.le hU
  have hh':=h.alongV hr.le hU
  let b:=a.level (a.w+r)
  let s:=t-r*a.speedV
  have hσ:b.σ s=u:=by unfold b s;rw [a.sweepV,hR];ring
  have ht:b.σ s≤b.atTrace b.v s:=by
    rw [hσ];exact hv.le.trans_eq (a.transferV r).symm
  have he:b.Depth c (b.σ s):=by
    rw [hσ];intro x hx
    exact hD _ ⟨hx.1,hx.2.trans hδ.le⟩
  exact High.cross (a:=b) (t:=s) hh' hf hw hi hc hh ht he
end High
end Sheet
end Chambers.Sct.Inlet
