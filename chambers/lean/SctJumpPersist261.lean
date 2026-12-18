import SctJumpDown261

/-! A surviving outer radius exists at every strong
    stop of a two-orbit chamber, even with a saddle
    connection and an opposite collision. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Jump
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
theorem Peak.place (k : Peak v a) : ∀ᶠ w in 𝓝 v,Place w → F w∈U → Frame w a:=by
  have hz:=(works k.q).prodMk k.smooth.continuousAt
  have hd : 0<det (F v) (a v):=k.pos.trans_eq (Ascend.determinant ..)
  filter_upwards [k.smooth.eventually_analyticAt,eventually_eventually_nhds.mpr k.solve,
    hz.eventually (Zeros.det_continuous.continuousAt.eventually_const_lt hd)] with w hs he hd hp hu
  obtain ⟨hp,m,hy,hm⟩:=hp
  have hh : a w=m:=by
    by_contra hn
    exact hd.not_gt (hm.1.2.2 _ he.self_of_nhds hn)
  exact ⟨hp,by rwa [hh],fun hc=>no_event hu (.inr (.inr (.inr hc))),by rwa [hh],hs,he⟩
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
end Chambers.Sct.Jump
