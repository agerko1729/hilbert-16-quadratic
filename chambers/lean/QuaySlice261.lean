import QuayClosed261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Quay
open FourCycles Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
open Ascend.Basin.Vale (Pin echo)
variable {p:Params} {m:Plane} {x y s t l r L I J:ℝ} {a:Patch→Plane} {u v d:Patch} {f:Coeff}
open Sct.Jump (Site Node F decode D dr dr_eq Hit returns window)
open Sct.Jump.Shoal.Keel (Shelf Visits)
open Sct.Jump (B Knot)
open Sct.Jump.Wire.Flex (Panel)
variable {c:Knot v} {z:ℝ}
open Sct.Jump.Reed (lane begin analytic derivative)
open Sct.Jump (scalar)
open Sct.Jump.Reed (edge alpha value)
open FourCycles.Restoration Ascend.Motion
open ChamberSourceVariation (ray)
open Sct.Jump (g g₀ g_smooth view_eq ratio_eq cols)
open Sct.Jump (Guide Rising tune tune_zero)
open Sct.Jump.Shoal.Keel (line line_move linear speed rising descend)
open Rock.Beacon (pack input forceGap)
open ChamberResponse (yA)
open Sct.Jump.Wire (vector)
open Sct.Jump.Fade (score)
variable {q C A Z:ℝ}

def imageAt (q:ℝ) (v:Site):Plane:=(v.2.1,v.1.2-Jetty.Dock.baseC q)
theorem theta (v:Site) (hv:v.1.1=q):(imageAt q v).2=(decode v).θ:=by
  rw [Jetty.Dock.theta_eq,←hv];rfl
theorem imcont (q:ℝ):Continuous (imageAt q):=by unfold imageAt;fun_prop
def Draw (f:Coeff) (q:ℝ) (b:Plane):=∃v,Cargo f v ∧ v.1.1=q ∧ imageAt q v=b
theorem Draw.bound {b:Plane} (hb:Draw f q b):4<b.1 ∧ 0<b.2:=by
  obtain ⟨v,h,hq,rfl⟩:=hb
  rw [theta v hq];exact ⟨Rock.Beacon.four h.fit.area h.fit.dn,h.fit.theta⟩
theorem Blocked.compact (hf:Blocked f) (hl:-(1/2)<q) (hq:q<0) {S:Set Plane} (hc:IsClosed S)
    (hS:∀b∈S,b.1≤A ∧ 0<b.2 ∧ b.2≤Z):IsCompact {b∈S|Draw f q b}:=by
  let T:=Rock.Beacon.cage q A Z ∩ (imageAt q ⁻¹' S) ∩ closure {w|Cargo f w}
  have ht:IsCompact T:=(Rock.Beacon.cage_compact.inter_right (hc.preimage (imcont q))).inter_right isClosed_closure
  have he:{b∈S|Draw f q b}=imageAt q '' T:=by
    ext b
    constructor
    · rintro ⟨hb,v,hv,hq',rfl⟩
      have hs:=hS _ hb
      rw [theta v hq'] at hs
      have H:=Rock.Beacon.cage_in hv.fit.area hv.fit.dn hs.1 hs.2.2
      rw [show (decode v).q=q from hq'] at H
      exact ⟨v,⟨⟨H,hb⟩,subset_closure hv⟩,rfl⟩
    rintro ⟨v,⟨⟨hv,hb⟩,h⟩,rfl⟩
    have he: v.1.1=q:=(Rock.Beacon.cage_base hv).1
    exact ⟨hb,v,hf.closed (hl.trans_eq he.symm) (he.trans_lt hq)
      ((hS _ hb).2.1.trans_eq (theta v he)) h,he,rfl⟩
  rw [he];exact ht.image (imcont q)
theorem push {b:Plane} (hf:Blocked f) (h:Cargo f v) (hv:v.1.1=q) (he:imageAt q v=b)
    (k:Peak v a) (hu:Inner a v x) (hd:Works a v x d) (h₀:d.1.1=0):
    ∀ᶠ t in 𝓝[>] (0:ℝ),Draw f q (b.1+t*d.2.1,b.2+t*d.1.2):=by
  filter_upwards [hd.opens k h.active hu hf.one h.settle] with t ht
  obtain ⟨w,hw,hw',hW⟩:=hf.turn ht
  refine ⟨w,hW,?_,?_⟩
  · rw [hw];simp [line,h₀,hv]
  rw [←he]
  unfold imageAt
  rw [hw,hw']
  simp [line];ring
theorem grow {b:Plane} (hf:Blocked f) (h:Draw f q b):∃y,b.1<y ∧ Draw f q (y,b.2):=by
  obtain ⟨v,hw,hq,he⟩:=h
  obtain ⟨a,x,k,hx⟩:=hw.inner
  obtain ⟨d,h₀,hpos,hd⟩:=rise k hw.active hx.1
  obtain ⟨t,h,h'⟩:= ((push hf hw hq he k hx hd (congrArg Prod.fst h₀)).and eventually_mem_nhdsWithin).exists
  simp only [h₀,Prod.snd_zero,mul_zero,add_zero] at h
  exact ⟨_,lt_add_of_pos_right _ (mul_pos h' hpos),h⟩
theorem unlimited (hf:Blocked f) (hl:-(1/2)<q) (hq:q<0) (h:Draw f q (A,Z)) (N:ℝ):∃y,N<y ∧ Draw f q (y,Z):=by
  by_contra! hn
  have hh {s:ℝ} (hs:Draw f q (s,Z)):s≤N:=le_of_not_gt (fun h=>hn s h hs)
  let S:=Iic N ×ˢ {Z}
  have hi:IsCompact {b∈S|Draw f q b}:=hf.compact (A:=N) (Z:=Z) hl hq (isClosed_Iic.prod isClosed_singleton)
    (fun b hb=>⟨hb.1,h.bound.2.trans_eq (mem_singleton_iff.mp hb.2).symm,(mem_singleton_iff.mp hb.2).le⟩)
  obtain ⟨⟨y,z⟩,⟨⟨_,hz⟩,hy⟩,hmax⟩:=hi.exists_isMaxOn ⟨(A,Z),⟨hh h,rfl⟩,h⟩ continuous_fst.continuousOn
  change z=Z at hz
  subst z
  obtain ⟨a,ha,hh'⟩:=grow hf hy
  exact ha.not_ge (hmax (a:=(a,Z)) ⟨⟨hh hh',rfl⟩,hh'⟩)
end Chambers.Quay
