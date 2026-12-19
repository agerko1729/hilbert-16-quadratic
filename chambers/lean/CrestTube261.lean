import CrestHeight261
import CrestBox261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Crest
open FourCycles (Params Loop)
open Ascend.Basin (Area Patch code form)
open Chambers.Affine
variable {p:Params} {s z:Plane} {L:Loop p.field} {M:ℝ}

open FourCycles (Surrounds)
theorem upperBound (p:Params) (hy:0<s.2) {K:Set Plane} (hc:IsCompact K) (hn:K.Nonempty):
    ∃ M,∀ᶠ w:Patch×Plane in 𝓝 (code p,s),∀ z∈K,bound (form w.1) w.2 z≤M:=by
  have ht:Continuous (bound p s):=by unfold bound a b;fun_prop
  obtain ⟨x,_,he⟩:=hc.exists_isMaxOn hn ht.continuousOn
  use bound p s x+1
  apply hc.eventually_forall_of_forall_eventually
  intro z hz
  let B:=fun w:(Patch×Plane)×Plane=>bound (form w.1.1) w.1.2 w.2
  have hw:ContinuousAt B ((code p,s),z):=by
    have hs:=hy.ne'
    unfold B bound a b form;fun_prop (disch:=assumption)
  have hl:B ((code p,s),z)<bound p s x+1:=(he hz).trans_lt (lt_add_one _)
  exact (hw.eventually_lt_const hl).mono fun w h=>h.le

theorem tube (hp:p.saddleRange) (hy:0<s.2):
    ∃ K:Set Plane, ∃ M, IsCompact K ∧ (∀ z∈K,0<z.2) ∧ ∀ᶠ w:Patch×Plane in 𝓝 (code p,s),
    ∀ (m:Plane) (L:Loop (form w.1).field), (form w.1).saddleRange → (form w.1).field.eval m=0 →
      0<m.2 → Surrounds (range L.z) m → (form w.1).field.eval w.2=0 → m.2<w.2.2 →
      ∀ z∈range L.z,z∈K ∧ z.2<w.2.2 ∧ |tan w.2 z|≤M:=by
  let u:=s.2+1
  let X:=span p u+1
  let c:=min s.2 (|p.A*p.t|/X/2)
  let K:=Icc (-X) X ×ˢ Icc c u
  have hu:0<u:=hy.trans (lt_add_one _)
  have hq:p.q≠0:=hp.2.2.1
  have hv:1+2*p.q≠0:=hp.2.2.2
  have hX:0<X:=by unfold X;linarith only [span_unit hq hu.le]
  have hpos:0< |p.A*p.t|/X:=div_pos (abs_pos.mpr (mul_ne_zero hp.1.ne' (by simpa [Params.t] using hv))) hX
  have hc:0<c:=lt_min hy (half_pos hpos)
  have hk:IsCompact K:=isCompact_Icc.prod isCompact_Icc
  have hn:K.Nonempty:=⟨(X,c),⟨neg_le_self hX.le,le_rfl⟩,le_rfl,(min_le_left ..).trans (lt_add_one s.2).le⟩
  obtain ⟨M,hM⟩:=upperBound p hy hk hn
  refine ⟨K,M,hk,fun _ hr=>hc.trans_le hr.2.1,?_⟩
  have h₁:ContinuousAt (fun w:Patch×Plane=>span (form w.1) u) (code p,s):=by
    have hh:=abs_ne_zero.mpr hq
    unfold span form;fun_prop (disch:=assumption)
  have h₂:ContinuousAt (fun w:Patch×Plane=> |(form w.1).A*(form w.1).t|/X) (code p,s):=by
    unfold Params.t form;fun_prop (disch:=assumption)
  have h₃:ContinuousAt (fun w:Patch×Plane=>w.2.2) (code p,s):=by fun_prop
  filter_upwards [hM,h₁.eventually_lt_const (show span p u<X from lt_add_one _),
    h₂.eventually_const_lt (show c< |p.A*p.t|/X from (min_le_right ..).trans_lt (half_lt_self hpos)),
    h₃.eventually_lt_const (show s.2<u from lt_add_one _)] with w hw ht hj hh m L hr he hm hL hs hd
  have H:=ceiling hr he hm hL hs hd
  have ha:∀ z∈range L.z, |z.1|≤X:=fun z hz=>(abscissa hr.2.2.1
    (fun y hy=>⟨(H _ hy).1.le,((H _ hy).2.trans hh).le⟩) z hz).trans ht.le
  have hK:range L.z⊆K:=fun z hz=>⟨abs_le.mp (ha _ hz),
    hj.le.trans (floor (fun y hy=>⟨(H _ hy).1,ha y hy⟩) hX _ hz),((H _ hz).2.trans hh).le⟩
  exact fun z hz=>⟨hK hz,(H _ hz).2,cone hs (hm.trans hd) (fun y hy=>⟨(H _ hy).2,hw _ (hK hy)⟩) _ hz⟩
end Chambers.Crest