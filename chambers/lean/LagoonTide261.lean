import LagoonFleet261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Keel
variable {X:Keel} {p:Plan} {b:Bool}
theorem Sound.at_shore (h:X.Sound) (hb:X.fringe b f) (hs:(X.decode b).sheet.ashore):
    (X.decode b).sheet.bears f:=by
  apply Sheet.bears.limit hs
  have he:Tendsto (fun X:Keel=>(X.decode b).sheet) (𝓝 X) (𝓝 (X.decode b).sheet):=(Tank.csh.continuousAt.comp (h.cont b)).tendsto
  exact he.frequently (hb.mono fun _ h=>h.2.2)
theorem North.valid (h:X.North) (hi:0<X.i) (ho:(field f).cycles.encard=1) (hb:X.fringe true f):X.Valid true:=by
  let a:=(X.decode true).sheet
  have hc:a.Inner:=⟨hi,h.m,h.r⟩
  have hv:=hc.valid h.q h.strict
  refine ⟨h.sound,⟨hv,hc,.inl ⟨rfl,rfl,?_⟩⟩,h.d⟩
  rcases h.sig.eq_or_lt with he|he
  · have hh:a.Straight:=⟨hv,hc,he.symm⟩
    exact ((h.sound.at_shore hb hh.clear.ashore).dark ho hh.clear).elim
  exact he
theorem Valid.heat (h:X.Valid b) (hb:X.fringe b f) (he:0≤X.base.first):Sheet.HighHeat f ∨ Sheet.LowHeat f:=by
  have hu:=h.2.1
  have hs:0≤(X.decode b).sheet.sign:=by
    rw [←h.base_eq] at he
    exact le_of_not_gt fun hn=>(hu.sign.mpr hn).not_ge he
  exact (h.1.at_shore hb (hu.good.glow hu.pos hs)).hot hu.pos hu.good hs
theorem North.plan (h:X.North) (hs:X.base.first≤0):∃p:Plan,X.Fleet p:=by
  have hk:0<2+X.κ:=by linarith only [h.K_low]
  have hp:0<X.d*(2+X.κ)/8:=div_pos (mul_pos h.d hk) (by norm_num)
  obtain ⟨q,hq,hq'⟩:=exists_between (lt_min (lt_min h.q.1 (sub_pos.mpr h.r)) hp)
  rw [lt_min_iff,lt_min_iff] at hq'
  let p:Plan:=⟨X.κ,X.d,q,X.Q,max X.I (8/(2+X.κ)+3),h.d,hq,h.q.2,by linarith only [hq'.2],
    lt_of_lt_of_le (by linarith) (le_max_right ..)⟩
  exact ⟨p,h,hs,rfl,le_rfl,hq'.1.1.le,le_rfl,by change 1+q≤_;linarith only [hq'.1.2],le_max_left ..⟩
def ready (X:Keel) (p:Plan):=p.q<X.Q ∧ 1+p.q<X.r ∧ X.I<p.bound
theorem Sound.ready_near (h:X.Sound) (ht:X.ready p):∀ᶠ Y in 𝓝 X,Y.ready p:=
  (h.cq.eventually_const_lt ht.1).and ((h.cr.eventually_const_lt ht.2.1).and (cI.continuousAt.eventually_lt_const ht.2.2))
def dock (p:Plan) (f:Coeff):Set Keel:={X|X.Fleet p ∧ X.fringe true f ∧ ¬X.ready p}
theorem dock_compact (p:Plan) (f:Coeff):IsCompact (dock p f):=by
  refine (compact_fleet p).of_isClosed_subset ?_ (fun _ ht=>ht.1)
  apply isClosed_of_closure_subset
  intro X hx
  have hh:=mem_closure_iff_frequently.mp hx
  have hp:=Fleet.limit (hh.mono fun _ h=>h.1)
  have hv:X∈closure {Y:Keel|Y.dark true f}:=closure_minimal
    (fun _ (h:_∈dock p f)=>mem_closure_iff_frequently.mpr h.2.1) isClosed_closure hx
  refine ⟨hp,mem_closure_iff_frequently.mp hv,?_⟩
  intro ht
  obtain ⟨_,hh,hk⟩:=(hh.and_eventually (hp.sound.ready_near ht)).exists
  exact hh.2.2 hk
theorem dock_bound (p:Plan) (ho:(field f).cycles.encard=1):
    ∃ε>0,∀X:Keel,X.Fleet p → X.fringe true f → X.credit≤ε → X.ready p:=by
  by_cases he:(dock p f).Nonempty
  swap
  · exact ⟨1,zero_lt_one,fun X hx hf _=>by by_contra hn;exact he ⟨X,hx,hf,hn⟩⟩
  obtain ⟨X,hx,hm⟩:=(dock_compact p f).exists_isMinOn he (fun _ hy=>hy.1.toNorth.ccredit.continuousWithinAt)
  have hv:0<X.i:=hx.1.i.lt_of_ne fun e=>hx.2.2 (hx.1.open_edge e.symm)
  obtain ⟨u,hu,hv⟩:=exists_between ((hx.1.toNorth.valid hv ho hx.2.1).credit)
  refine ⟨u,hu,?_⟩
  intro Y hy hh ht
  by_contra! hn
  exact hv.not_ge ((hm (show Y∈dock p f from ⟨hy,hh,hn⟩)).trans ht)
def highland (p:Plan) (f:Coeff) (ε:ℝ):Set Keel:={X|X.Fleet p ∧ X.fringe true f ∧ ε≤X.credit}
theorem highland_compact (p:Plan) (f:Coeff) (ε:ℝ):IsCompact (highland p f ε):=by
  refine (compact_fleet p).of_isClosed_subset ?_ (fun _ ht=>ht.1)
  apply isClosed_of_closure_subset
  intro X hx
  have hh:=mem_closure_iff_frequently.mp hx
  have hp:=Fleet.limit (hh.mono fun _ h=>h.1)
  have hv:X∈closure {Y:Keel|Y.dark true f}:=closure_minimal
    (fun _ (h:_∈highland p f ε)=>mem_closure_iff_frequently.mpr h.2.1) isClosed_closure hx
  exact ⟨hp,mem_closure_iff_frequently.mp hv,closed_le continuousAt_const hp.toNorth.ccredit (hh.mono fun _ h=>h.2.2)⟩
theorem dark.fringe (h:X.dark b f):X.fringe b f:=mem_closure_iff_frequently.mp (subset_closure h)
end Lagoon.Keel
end Chambers.Sct.Inlet
