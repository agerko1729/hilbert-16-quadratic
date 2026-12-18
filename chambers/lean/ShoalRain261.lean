import ShoalDown261

/-! The outer orbit survives at a strong limit of the split two-orbit row. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
variable {p:Params}
variable {l r:ℝ}
structure Spread (f : Coeff) (u : Site) (a : Site→Plane) (v : Site) (x : ℝ) : Prop where
  frame : Peak v a
  strong : 0<(decode v).α
  hit : Hit a v x
  some : ∃ᶠ w : Node in 𝓝 (x,v),Outer a w.2 w.1 ∧ w.2∈room f u

theorem Peak.window (h : Peak v a) (hh : window a v l r) : ∀ᶠ w in 𝓝 v,window a w l r:=by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro x hz
  have ha : ContinuousAt (fun w : Site×ℝ=>(w.2,w.1)) (v,x):=by fun_prop
  exact ha.eventually (h.at_ray (hh _ hz)).2


theorem burst_above (h : Burst a v l r) (hk : Peak v a) (hl : l≤r) : ∀ᶠ w in 𝓝 v,Burst a w l r:=by
  have ha (x : ℝ) (hx : x∈Icc l r) : ContinuousAt (fun z=>D a (x,z)) v:=
    (hk.at_ray (h.1 _ hx)).1.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  exact (hk.window h.1).and (((ha _ ⟨le_rfl,hl⟩).eventually_lt_const h.2.1).and
    ((ha _ ⟨hl,le_rfl⟩).eventually_lt_const h.2.2))

namespace Spread
variable (k : Spread f u a v x)
include k
theorem ends : ∃ l r,x∈Ioo l r ∧ Burst a v l r:=by
  obtain ⟨l,r,hl,hx,hx',h₁,h₂,hh⟩:=Ascend.sink_window k.hit (k.frame.tr_neg k.strong) k.hit.ray.pos le_rfl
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

theorem allows (hf : Fixed v) (hh : x∈Ioo l r) :
    (∃ t∈Ioo l r,0<D a (t,v)) ∨ 0<Ascend.Motion.col (D a) B (x,v):=by
  by_cases hn : ∃ t∈Ioo l r,0<D a (t,v)
  · exact .inl hn
  right
  have hmax : IsLocalMax (scalar a v) x:=by
    filter_upwards [Ioo_mem_nhds hh.1 hh.2] with y hy
    have hz : scalar a v x=0:=sub_eq_zero.mpr k.hit.fix
    rw [hz]
    exact le_of_not_gt fun he=>hn ⟨y,hy,he⟩
  exact k.frame.bias k.strong hf ⟨k.hit,(dr_eq (k.frame.at_hit k.hit).differentiableAt).trans hmax.deriv_eq_zero⟩
end Spread
structure Rain (f : Coeff) (u : Site) (a : Site→Plane) (v : Site) (x:ℝ):Prop where
  peak : Peak v a
  exits : (x=0 ∧ (decode v).α=0) ∨ Down a v x
  some : ∃ᶠ w:Node in 𝓝 (x,v),Outer a w.2 w.1 ∧ w.2∈room f u

theorem Bed.rain (h : Bed f u) (hv : v∈shell f u) (k : Peak v a) : ∃ x,Rain f u a v x:=by
  by_contra! hn
  apply mem_closure_iff_frequently.mp hv
  apply Filter.mem_iff_ultrafilter.mpr
  intro p hl
  apply Ultrafilter.eventually_not.mpr
  intro hh
  have ht : ∀ᶠ w in (p:Filter Site), ∃ r,Outer a w r:=by
    filter_upwards [hh,k.place.filter_mono hl] with w hw ha
    have hu:=hw.2.2.2.target_mem
    exact (ha hw.2.2.1 hu).outer hu ((count hw.2.2.2).symm.trans h.two)
  obtain ⟨r,hr⟩:=ht.choice
  have hi:=tendsto_id.mono_left hl
  obtain ⟨x,hx,hx'⟩:=k.down_limit hi (hr.mono fun _ h=>h.downward)
  apply hn x
  refine ⟨k,?_,(hx.prodMk_nhds hi).frequently (hr.and hh).frequently⟩
  rcases hx' with hz|hz
  · exact .inl hz
  right
  have hg:=le_of_tendsto ((k.at_slope hz).continuousAt.tendsto.comp (hx.prodMk_nhds hi))
    (hr.mono fun _ h=>h.down.le)
  exact ⟨hz,(dr_eq (k.at_hit hz).differentiableAt).symm.trans_le hg⟩
theorem Rain.strong (h : Rain f u a v x) (ha : 0<(decode v).α) : Spread f u a v x:=
  ⟨h.peak,ha,(h.exits.resolve_left (fun e=>ha.ne' e.2)).1,h.some⟩
theorem Bed.survives (h : Bed f u) (hv : v∈shell f u) (ha : 0<(decode v).α) :
    ∃ a x, Spread f u a v x ∧ Down a v x:=by
  obtain ⟨a,hp⟩:=peak (h.well hv) (h.excess hv)
  obtain ⟨x,hk⟩:=h.rain hv hp
  exact ⟨a,x,hk.strong ha,hk.exits.resolve_left fun e=>ha.ne' e.2⟩

end Chambers.Sct.Jump.Shoal
