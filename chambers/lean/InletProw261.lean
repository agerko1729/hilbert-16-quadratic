import InletTempo261

/-! Estimate on the return when crossing the weak
    invariant-secant test in a positive collar. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable {a:Sheet} {c i δ:ℝ}
theorem Sea.sweep (h:a.Sea c i) (hh:Wave (a,t)) (hx:1≤x):0<(1+a.q)*x+a.nk i-a.q*a.u:=by
  have he:=mul_pos hh.1.1.1 (sub_pos.mpr (hh.2.1.2.1.trans_le hx))
  change 0<a.q*(x-a.u) at he
  linarith only [he,h.2.2.2.1,hx]
theorem Sea.below (h:a.Sea c i) (hh:Wave (a,t)) (he:a.wk i=0) (hx:x∈Icc 1 i):a.wk x≤0:=by
  linarith only [he,a.af i x,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2) (h.sweep hh hx.1).le]
def Depth (a:Sheet) (c δ:ℝ):=∀s∈Icc 0 δ,∃i,a.Sea c i ∧ a.wk i=s
theorem Sea.opened (h:a.Sea c i) (hh:Wave (a,t)) (hi:1≤ i) (he:a.wk i=0):∃δ>0,a.Depth c δ:=by
  obtain ⟨l,r,hr,hg⟩:=mem_nhds_iff_exists_Ioo_subset.mp h.near
  obtain ⟨z,hz,hz'⟩:=exists_between hr.2
  have hc:Continuous a.wk:=by unfold wk;fun_prop
  have hd:0<a.wk z:=by linarith only [he,a.af i z,mul_pos (sub_pos.mpr hz) (h.sweep hh (hi.trans hz.le))]
  refine ⟨a.wk z,hd,fun s hs=>?_⟩
  obtain ⟨x,hx,e⟩:=intermediate_value_Icc hz.le hc.continuousOn (show s∈Icc (a.wk i) (a.wk z) by rwa [he])
  exact ⟨x,hg ⟨hr.1.trans_le hx.1,hx.2.trans_lt hz'⟩,e⟩
theorem Wave.depth (h:Wave (a,t)) (hs:a.σ 0<0):∃c i δ,1< i ∧ a.Sea c i ∧ a.wk i=0 ∧ 0<δ ∧ a.Depth c δ:=by
  have hl:a.wk 1<0:=by rwa [a.ak,add_zero] at hs
  have hu:a.u<1:=h.2.1.2.1
  have hv:1<a.v:=h.2.1.2.2
  have hr:0<a.wk a.v:=by unfold wk;linarith only [mul_pos (one_pos.trans hv) (sub_pos.mpr (hu.trans hv))]
  have hc:Continuous a.wk:=by unfold wk;fun_prop
  obtain ⟨i,hi,he⟩:=intermediate_value_Icc hv.le hc.continuousOn ⟨hl.le,hr.le⟩
  have hx:1< i:=hi.1.lt_of_ne (by rintro rfl;exact hl.ne he)
  have hy:i<a.v:=hi.2.lt_of_ne (by rintro rfl;exact hr.ne' he)
  obtain ⟨c,hc⟩:=still h.2.1.1 h.1.1 ⟨hu.trans hx,hy⟩ he
  obtain ⟨δ,hd,hD⟩:=hc.opened h hx.le he
  exact ⟨c,i,δ,hx,hc,he,hd,hD⟩
theorem Depth.go (hd:a.Depth c (a.σ t)) (h:Wave (a,t)) (hi:i<a.v) (hc:0<c)
    (hx:x∈Icc 0 (i-1)) (hh:Wave (a.safeW c i t x)) (hw:(a.safeW c i t x).2^2<4*(a.safeW c i t x).1.Δ):Push (a.safeW c i t) x:=by
  have he:=a.adjustedW c i t hi hx
  rw [he] at hw hh
  refine ⟨_,a.dsafe c t i hi hx,?_⟩
  rw [he]
  let r:=1+x
  have hr:r∈Icc 1 i:=by unfold r;constructor <;>linarith only [hx.1,hx.2]
  have hp:=one_pos.trans_le hr.1
  have hs:=h.quiet hi hc hr
  obtain ⟨j,hj,hh'⟩:=hd _ ⟨hs.1.le,hs.2⟩
  have hB:=a.scaledW hp
  have hm:(a.turnW r).Sea (c*r) (1/r*j):=by
    have hh:=hB.sea hj
    simpa only [one_div,div_inv_eq_mul] using hh
  have hj':(a.turnW r).wk (1/r*j)=(a.turnW r).σ (a.slideW c t r):=by
    rw [hB.wk,hh',a.colour c t hp];ring_nf
  intro z hz
  obtain ⟨b,hb⟩:=Wave.capward hh hm hj' hw.le hz
  refine ⟨r⁻¹*b,?_⟩
  change fderiv ℝ Hit.D (out (a.passW c t r),z) (r⁻¹ • ((a.turnW r).oar (a.slideW c t r) (c*r),b))<0
  rw [map_smul,smul_eq_mul];exact mul_neg_of_pos_of_neg (inv_pos.mpr hp) hb
end Sheet
end Chambers.Sct.Inlet
