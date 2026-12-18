import SctJumpOuter261

/-! The closure of a two-orbit chamber at a
    strong noncircuit point contains an outer
    ray limit, which is necessarily neutral if
    the field is on the discriminant. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Jump
variable {a : Site→Plane} {v : Site} {x l r : ℝ} {f : Coeff}
structure Fall (f : Coeff) (a : Site→Plane) (v : Site) (x : ℝ) : Prop where
  frame : Frame v a
  hit : Hit a v x
  some : ∃ᶠ u : Node in 𝓝 (x,v),Outer a u.2 u.1 ∧ JoinedIn U f (F u.2)

theorem Frame.arrives (h : Frame v a) (hc : Close f v) (ho : (field f).cycles.encard=2) :
    ∃ x,Fall f a v x:=by
  by_contra! hn
  apply hc
  apply Filter.mem_iff_ultrafilter.mpr
  intro p hl
  apply Ultrafilter.eventually_not.mpr
  intro hh
  obtain ⟨r,hr⟩:=((hh.and (h.stable.filter_mono hl)).mono fun _ h=>h.2.outer h.1.target_mem ((count h.1).symm.trans ho)).choice
  have hi:=tendsto_id.mono_left hl
  obtain ⟨x,hx,hx'⟩:=h.compact hi (hr.mono fun _ h=>h.hit)
  exact hn x ⟨h,hx',(hx.prodMk_nhds hi).frequently (hr.and hh).frequently⟩
theorem Frame.window (h : Frame v a) (hh : window a v l r) : ∀ᶠ w in 𝓝 v,window a w l r:=by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro x hz
  have ha : ContinuousAt (fun w : Site×ℝ=>(w.2,w.1)) (v,x):=by fun_prop
  exact ha.eventually (h.at_ray (hh _ hz)).2

def Burst (a : Site→Plane) (v : Site) (l r : ℝ):=window a v l r ∧ D a (l,v)<0 ∧ D a (r,v)<0
theorem Burst.near (h : Burst a v l r) (hk : Frame v a) (hl : l≤r) : ∀ᶠ w in 𝓝 v,Burst a w l r:=by
  have ha (x : ℝ) (hx : x∈Icc l r) : ContinuousAt (fun z=>D a (x,z)) v:=
    (hk.at_ray (h.1 _ hx)).1.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  exact (hk.window h.1).and (((ha _ ⟨le_rfl,hl⟩).eventually_lt_const h.2.1).and
    ((ha _ ⟨hl,le_rfl⟩).eventually_lt_const h.2.2))

namespace Fall
variable (k : Fall f a v x)
include k
theorem ends : ∃ l r,x∈Ioo l r ∧ Burst a v l r:=by
  obtain ⟨l,r,hl,hx,hx',h₁,h₂,hh⟩:=Ascend.sink_window k.hit k.frame.tr_neg k.hit.ray.pos le_rfl
  have he : window a v l r:=fun _ hz=>hh _ ⟨hl.trans_le hz.1,hz.2⟩
  refine ⟨l,r,⟨hx,hx'⟩,he,h₁,lt_of_le_of_ne ?_ h₂⟩
  by_contra! hn
  change 0<D a (r,v) at hn
  have hb : ContinuousAt (fun w:Node=>(r,w.2)) (x,v):=by fun_prop
  have ha : ∀ᶠ w:Node in 𝓝 (x,v),w.1∈Ioo l r ∧ window a w.2 l r ∧ 0<D a (r,w.2) :=
    (continuousAt_fst.eventually_mem (Ioo_mem_nhds hx hx')).and ((continuousAt_snd.eventually (k.frame.window he)).and
      (hb.eventually ((k.frame.at_ray (he _ ⟨(hx.trans hx').le,le_rfl⟩)).1.continuousAt.eventually_const_lt hn)))
  obtain ⟨w,⟨hg,_⟩,hw,hv,ht⟩:=(k.some.and_eventually ha).exists
  exact (hg.far hw.2 (fun _ h=>hv _ ⟨hw.1.le.trans h.1,h.2⟩)).not_gt ht

theorem unit (hf : Fixed v) (hn : F v∉U) : Unit a v x:=by
  obtain ⟨l,r,h,hb⟩:=k.ends
  have hmax : IsLocalMax (scalar a v) x:=by
    filter_upwards [Ioo_mem_nhds h.1 h.2] with y hy
    have hz : scalar a v x=0:=sub_eq_zero.mpr k.hit.fix
    rw [hz]
    exact le_of_not_gt fun he=>hn (k.frame.pair_free hf hb.1 hy hb.2.1 he hb.2.2)
  exact ⟨k.hit,(dr_eq (k.frame.at_hit k.hit).differentiableAt).trans hmax.deriv_eq_zero⟩
end Fall
end Chambers.Sct.Jump
