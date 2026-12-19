import QuayShift261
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
open Sct.Jump (Close)
open Sct.Jump.Reed (add)
def Arrive (f:Coeff) (v:Site):=∃ᶠ t in 𝓝[<] (0:ℝ),Initial (lane v t) ∧ JoinedIn U f (F (lane v t))
theorem Arrive.close (h:Arrive f v):Close f v:=(from_left v).frequently (h.mono fun _ h=>h.2)
theorem Arrive.enter (h:Arrive f v) (k:Peak v a) (ho:(field f).cycles.encard=1):
    ∃ᶠ t in 𝓝[<] (0:ℝ),Sct.Jump.Wire.Flex.Edge (decode (lane v t)) ∧ ∃ x,Solo a (lane v t) x:=by
  refine (h.and_eventually ((from_left v).eventually k.place)).mono ?_
  rintro t ⟨⟨hi,hj⟩,hh⟩
  have h₁:=hh hi.toShore
  exact ⟨Sct.Jump.Wire.Flex.edge hi.fit.area hi.fit.dn,h₁.linked (h₁.tr_neg hi.active) hj ho⟩
theorem Arrive.clear (h:Arrive f v) (k:Shore v) (ho:(field f).cycles.encard=1):¬circuit (F v):=by
  obtain ⟨a,ha⟩:=k.peak
  intro hi
  obtain ⟨c,P,hP⟩:=panel ha hi
  have hv:=from_left v
  obtain ⟨t,⟨he,x,hx⟩,hu,hg,ht⟩:=((h.enter ha ho).and_eventually
    ((hv.eventually (toward ha k.fit.sun P hP)).and
      (((sign P hP).filter_mono nhdsWithin_le_nhds).and eventually_mem_nhdsWithin))).exists
  exact (sign_eq_neg_one_iff.mp (hg.trans (sign_neg ht))).asymm (hu he x hx)

structure Last (f:Coeff) (v:Site):Prop extends Shore v where
  arrive:Arrive f v
  stop:F v∉U
theorem end_bad (k:Shore v) (hz:(decode v).α=0):F v∉U:=by
  obtain ⟨a,h⟩:=k.peak
  intro hn
  apply no_event hn
  left
  exact ⟨a v,h.solve.self_of_nhds,.inr ⟨h.pos.trans_eq (Ascend.determinant ..),
    (Ascend.trace ..).symm.trans (h.trace_eq.mpr hz)⟩⟩
theorem stop (k:Initial v) (hj:JoinedIn U f (F v)):∃ x∈Ioc 0 (edge v),Last f (lane v x):=by
  let S:Set ℝ:={t | t∈Ico 0 (edge v) ∧ JoinedIn U f (F (lane v t))}
  have hs:0∈S:=⟨⟨le_rfl,k.pos⟩,by rwa [begin]⟩
  have hc:closure S⊆Icc 0 (edge v):=closure_minimal (fun _ h=>Ico_subset_Icc_self h.1) isClosed_Icc
  obtain ⟨x,hx,hh⟩:=(isCompact_Icc.of_isClosed_subset isClosed_closure hc).exists_isGreatest ⟨0,subset_closure hs⟩
  have hz:=hc hx
  have hw:=k.shift hz
  let P:=F ∘ lane v
  have ht:ContinuousAt P x:=(show ContinuousAt F (lane v x) from model_cont hw.fit.toIndex).comp (analytic v x).continuousAt
  have hu:P x∉U:=by
    intro hU
    have he:x<edge v:=hz.2.lt_of_ne (fun e=>end_bad hw (by rw [alpha,e,sub_self,zero_div]) hU)
    have h':∀ᶠ t in 𝓝 x,JoinedIn U (P x) (P t):=ht.eventually (Duet.Hyper.near_join hU)
    obtain ⟨y,hy,he'⟩:=((mem_closure_iff_frequently.mp hx).and_eventually h').exists
    have hf:=hy.2.trans he'.symm
    obtain ⟨t,ht,hh'⟩:=((show ∀ᶠ t in 𝓝[>] x,t∈Ioo x (edge v) from Ioo_mem_nhdsGT he).and
      (h'.filter_mono nhdsWithin_le_nhds)).exists
    exact ht.1.not_ge (hh (subset_closure ⟨⟨hz.1.trans ht.1.le,ht.2⟩,hf.trans hh'⟩))
  have ha:0<x:=hz.1.lt_of_ne (fun e=>hu (by rw [←e];exact hs.2.target_mem))
  refine ⟨x,⟨ha,hz.2⟩,hw,?_,hu⟩
  have h₁:Tendsto (fun t:ℝ=>t-x) (𝓝 x) (𝓝 0):=by simpa using (continuousAt_id (x:=x)).tendsto.sub_const x
  apply frequently_nhdsWithin_iff.mpr
  apply h₁.frequently
  refine (mem_closure_iff_frequently.mp hx).mono ?_
  intro t ht
  have he:t<x:=(hh (subset_closure ht)).lt_of_ne (fun e=>hu (e ▸ ht.2.target_mem))
  rw [add,add_sub_cancel]
  exact ⟨⟨k.step ht.1,ht.2⟩,sub_neg.mpr he⟩

theorem Peak.danger (k:Peak v a) (ha:0<(decode v).α) (hc:¬circuit (F v)) (hu:F v∉U):
    ∃x,Critical a v x:=by
  have he:=not_not.mp (mt (regular_iff _).mpr hu)
  have hb:=k.room.nobad ((Ascend.trace ..).symm.trans_ne (k.tr_neg ha).ne)
  have hn:=((he.resolve_left hb).resolve_left k.room.inf).resolve_right hc
  obtain ⟨x,hx⟩:=find k.room k.height hn
  exact ⟨x,k.convert.mpr hx⟩
theorem Last.contact (h:Last f v) (ho:(field f).cycles.encard=1) (ha:0<(decode v).α) (k:Peak v a):∃x,Inner a v x:=by
  obtain ⟨x,hx⟩:=k.danger ha (h.arrive.clear h.toShore ho) h.stop
  exact ⟨x,inner k ((h.arrive.enter k ho).mono fun _ h=>h.2) hx⟩
theorem Last.push (h:Last f v) (hz:(decode v).α=0) (k:Peak v a):
    ∀ᶠ t in 𝓝[>] (0:ℝ),0<D a (t,v):=by
  obtain ⟨he,hw⟩:=k.focus hz
  have hs:0<(decode v).θ/(decode v).β-(decode v).f (decode v).p:=
    sub_pos.mpr ((lt_div_iff₀ hw.beta).mpr (by rw [mul_comm];exact h.fit.limit))
  obtain ⟨g,b,hb,hc,hg,_,ht⟩:=((hw.cubic (sub_pos.mp hs).ne').order_sign hw).2
  filter_upwards [eventually_mem_nhdsWithin,ht,(hc.eventually_const_lt (hg.symm ▸ mul_pos hb hs)).filter_mono nhdsWithin_le_nhds]
    with t ht hv hh
  change 0<rayReturn (decode v).field (a v) t-t
  rw [he,hv];exact mul_pos (pow_pos ht _) hh
theorem Last.none (h:Last f v) (ho:(field f).cycles.encard=1) (hz:(decode v).α=0) (k:Peak v a):
    ¬∃G,(field (F v)).PeriodicOrbit G:=by
  rintro ⟨G,hG⟩
  have hs:=k.room.surround hG
  change (decode v).field.PeriodicOrbit G at hG
  obtain ⟨u,_,hu,he⟩:=launches hG hs
  have hx:Hit a v (u true):=⟨k.eval,k.height,disk_return hG hs k.eval (horiz _) hu (he true) _ ⟨hu,le_rfl⟩,
    periodic_fixed hG hs k.eval (horiz _) hu (he true)⟩
  exact no_hit k hz (h.push hz k) ((h.arrive.enter k ho).mono fun _ h=>h.2) hx

end Chambers.Quay
