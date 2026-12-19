import PorticoCanopy261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Local
open Hinge.Pier (Yard)
open FourCycles.Confinement (HasRay ZeroTrace Signed)
open RootsChart
open FourCycles.Confinement.Hopf (Half)
open FourCycles.Focus.General (D4 D6 D8 mode)
variable {H:Signed (field f) 0} {B:Half H} {r s:ℝ} {u:Data}
open Data (model)
lemma enter (h:Border f g) (ho:Solo f) (he:Yard g 0):∃ᶠk in 𝓝 g,Alone k ∧ JoinedIn U (-f) k:=by
  have ht:Continuous (fun g:Coeff=>(g,(0:Plane))):=by fun_prop
  exact (h.and_eventually ((ht.tendsto _).eventually he.near)).mono (fun _ h=>⟨ho.alone h.1.2.2 (h.2 h.1.1) h.1.2.1,h.1.2.2⟩)
lemma Quill.street (h:Quill u) (H:Signed (field (model u)) 0):
    ∃r>0,(∀ᶠv in 𝓝 u,Quill v→Dusk H r (model v)) ∧ (∀ᶠk in 𝓝 (model u),Alone k→Dusk H r k) ∧
    (∀ᶠv in 𝓝 ((model u,0):Leaf),Dusk H r v.1→0<v.2→Ruddy (lower v) ∧ Dusk H r (lower v) ∧ ∀x∈Ioo 0 r,¬Hit (lower v) x):=by
  obtain ⟨R,hR,hd⟩:=h.dim H
  obtain ⟨S,hS,hs⟩:=FourCycles.Confinement.prod_radius ((physical H (weak u)).and (an_front H).eventually_analyticAt)
  obtain ⟨T,hT,ht⟩:=decline H (weak u) Data.zero
  obtain ⟨r,hr,hh⟩:=exists_between (lt_min hR (lt_min hS hT))
  rw [lt_min_iff,lt_min_iff] at hh
  have hp:∀ᶠk in 𝓝 (model u),vel k 0=0→∀x∈Ioc 0 r,HasRay (field k) 0 x ∧ gap k x=x*front H (k,x):=by
    filter_upwards [hs] with k hk hz x hx
    exact (hk x (by rw [abs_of_pos hx.1];exact hx.2.trans_lt hh.2.1)).1 hz hx.1
  have hw:ContinuousAt (fun k=>front H (k,r)) (model u):=
    ((hs.self_of_nhds r (by rw [abs_of_pos hr];exact hh.2.1)).2.continuousAt.comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl)
  have he:=hd.self_of_nhds h r ⟨hr,hh.1⟩
  refine ⟨r,hr,?_,?_,?_⟩
  · exact hd.mono fun _ h hk=>⟨Data.zero,Data.trace.le,fun _ hs=>(h hk _ ⟨hs.1,hs.2.trans hh.1⟩).le⟩
  · filter_upwards [hw.eventually_lt_const he,hp] with k he hk ha
    exact Alone.dusk ha hr he (hk ha.room.zero)
  have hi:Tendsto lower (𝓝 (model u,0)) (𝓝 (model u)):=by simpa only [lower_start] using smooth_lower.continuous.tendsto (model u,0)
  filter_upwards [ht,hi.eventually hp] with v hv he hd ht
  have hr:Ruddy (lower v):=lower_ruddy hd.1 hd.2.1 ht
  have hm (x:ℝ) (hx:x∈Ioo 0 r):front H (lower v,x)<0:=(hv ht _ ⟨hx.1,hx.2.trans hh.2.2⟩).trans_le (hd.2.2 _ hx)
  refine ⟨hr,⟨hr.1,hr.2.le,fun _ hs=>(hm _ hs).le⟩,fun x hx h=>?_⟩
  exact ((he hr.1 _ ⟨hx.1,hx.2.le⟩).2.trans_lt (mul_neg_of_pos_of_neg hx.1 (hm _ hx))).ne h.2
lemma Quill.spread (h:Quill u) (hb:Border f (model u)) (hc:¬circuit (model u)) (ho:Solo f) (hn:¬Known f):
    ∀ᶠz in 𝓝 u,Quill z→Border f (model z):=by
  have hy:=Data.yard h.1.base
  obtain ⟨H⟩:=(weak u).sectionFlow
  obtain ⟨r,hr,h₁,h₂,h₃⟩:=h.street H
  have hi:Tendsto lower (𝓝 (model u,0)) (𝓝 (model u)):=by simpa only [lower_start] using smooth_lower.continuous.tendsto (model u,0)
  have hu:∀ᶠv in 𝓝 ((model u,0):Leaf),ContinuousAt lower v ∧ (Dusk H r v.1→0<v.2→lower v∈U):=by
    filter_upwards [h₃,hi.eventually (uniform hy hc (h.1.neutral_free hb hc ho hn) hr)] with v hh hw
    exact ⟨smooth_lower.continuous.continuousAt,fun he hp=>hw (hh he hp).1 (fun _ h hi=>(hh he hp).2.2 _ h hi.1)⟩
  obtain ⟨t,ht⟩:=(Quay.connect (h₁.self_of_nhds h) hu).exists
  simp only [lower_start] at ht
  obtain ⟨k,⟨hk,hj⟩,hv,hg⟩:=((enter hb ho hy).and_eventually (ht.and h₂)).exists
  have he:=hj.trans (hv (hg hk) hk.reg)
  have hp:∀ᶠv in 𝓝 ((model u,0):Leaf),Dusk H r v.1→0<v.2→Ruddy (lower v) ∧ JoinedIn U (-f) (lower v):=by
    filter_upwards [hu,h₃,hi.eventually ht] with v hh hv ht ha hs
    exact ⟨(hv ha hs).1,he.trans (ht (hv ha hs).2.1 (hh.2 ha hs)).symm⟩
  have hj:Continuous (fun v:Data=>(model v,(0:ℝ))):=Data.continuous.prodMk continuous_const
  filter_upwards [h₁,(hj.tendsto u).eventually (eventually_eventually_nhds.mpr hp)] with v hv hp hs
  let G:=fun x:ℝ=>(model v,x)
  have hh:Tendsto G (𝓝[>] 0) (𝓝 (model v,0)):=tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hk:Tendsto (lower ∘ G) (𝓝[>] 0) (𝓝 (model v)):=by simpa only [lower_start] using (smooth_lower.continuous.tendsto _).comp hh
  apply hk.frequently;apply Eventually.frequently
  filter_upwards [hh.eventually hp,eventually_mem_nhdsWithin] with x hi hx
  obtain ⟨⟨hz,ht⟩,hc⟩:=hi (hv hs) hx;exact ⟨hz,ht,hc⟩
end Local
end Chambers.Portico
