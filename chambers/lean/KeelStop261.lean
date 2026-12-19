import KeelBias261

/-! Every constrained regular one-orbit member
    reaches a contact or the trace wall, with
    the same four base coordinates. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Keel
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
def Arrive (f:Coeff) (v:Site):=∃ᶠ t in 𝓝[<] (0:ℝ),Initial (lane v t) ∧ JoinedIn U f (F (lane v t))
theorem Arrive.close (h:Arrive f v):Close f v:=(from_left v).frequently (h.mono fun _ h=>h.2)
theorem Arrive.enter (h:Arrive f v) (k:Peak v a) (ho:(field f).cycles.encard=1):
    ∃ᶠ t in 𝓝[<] (0:ℝ),High (decode (lane v t)) ∧ ∃ x,Solo a (lane v t) x:=by
  refine (h.and_eventually ((from_left v).eventually k.place)).mono ?_
  rintro t ⟨⟨hi,hj⟩,hh⟩
  exact ⟨hi.well,(hh hi.place hj.target_mem).linked hj ho⟩
theorem Arrive.clear (h:Arrive f v) (k:Shore v) (ho:(field f).cycles.encard=1):¬circuit (F v):=by
  obtain ⟨a,ha⟩:=k.peak
  exact recedes ha k (h.enter ha ho)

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
  have ht:ContinuousAt P x:=(works (v:=lane v x) hw.well.mode.2.2.1).comp (analytic v x).continuousAt
  have hu:P x∉U:=by
    intro hU
    have he:x<edge v:=hz.2.lt_of_ne (fun e=>end_bad hw (by rw [alpha k.well,e,sub_self,zero_mul]) hU)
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

theorem Last.contact (h:Last f v) (ho:(field f).cycles.encard=1) (ha:0<(decode v).α) (k:Peak v a):
    ∃x,Unit a v x:=by
  have hc:=h.arrive.clear h.toShore ho
  exact ((k.regular_near ha).self_of_nhds h.wet hc).danger h.stop

end Chambers.Sct.Jump.Shoal.Keel