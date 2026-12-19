import LagoonOar261
import LagoonTide261

/-! At a maximizer of saddle trace, the horizontal projective
    square moves forward except at the angular index constraint.
    There a slightly tilted square at the last root improves
    that index and decreases the horizontal one. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Keel
variable {X:Keel} {p:Plan} {ε:ℝ}
theorem Route.high (h:X.Route true) (ho:(field f).cycles.encard=1) (he:X∈highland p f ε)
    (hr:X.credit≤ε → X.ready p):∃Y∈highland p f ε,X.d<Y.d:=by
  obtain ⟨hm,hf,hc⟩:=he
  rcases lt_or_ge ε X.credit with hc|hh
  · obtain ⟨v,hv,hu⟩:=h.oar ho hf
    obtain ⟨t,⟨hd,hq,hk,hi,ht,hr⟩,hs⟩:=(hu.and ((hv.eventually (hm.toNorth.ccredit.eventually_const_lt hc)).filter_mono nhdsWithin_le_nhds)).exists
    refine ⟨v t,⟨?_,hd.fringe,hs.le⟩,ht⟩
    exact ⟨hd.1.north,hd.2.1.le,hk.trans hm.fixed,hm.time.trans ht.le,
      hm.lower.trans_eq hq.symm,hq.trans_le hm.upper,hm.wide.trans hr.le,hi.trans_le hm.budget⟩
  obtain ⟨u,hu,hm'⟩:=h.1.star
  have hd:=hu.arc h ho hf (row₀ X u) (X.dr u)
  have ht:Tendsto (X.row u) (𝓝 0) (𝓝 X):=by simpa only [row₀] using (X.dr u).continuousAt.tendsto
  obtain ⟨t,hp,hd,he,hv⟩:=(eventually_mem_nhdsWithin.and (hd.and (hm'.and
    ((ht.eventually (hm.sound.ready_near (hr hh))).filter_mono nhdsWithin_le_nhds)))).exists
  obtain ⟨hl,hk⟩:=he hd.1.north
  have hi:X.d<(X.row u t).d:=by rw [rowd];exact lt_add_of_pos_right _ hp
  refine ⟨_,⟨?_,hd.fringe,hc.trans hk.le⟩,hi⟩
  exact ⟨hd.1.north,hd.2.1.le,(X.rowκ u t).trans hm.fixed,hm.time.trans hi.le,
    hv.1.le,hl.le.trans hm.upper,hv.2.1.le,hv.2.2.le⟩
theorem dark.high (h:X.dark true f) (ho:(field f).cycles.encard=1):Sheet.HighHeat f ∨ Sheet.LowHeat f:=by
  obtain ⟨p,hp⟩:=h.1.north.plan h.2.1.le
  obtain ⟨ε,hε,hg⟩:=dock_bound p ho
  let c:=min ε X.credit
  have hc:0<c:=lt_min hε h.1.credit
  have hy:X∈highland p f c:=⟨hp,h.fringe,min_le_right ..⟩
  obtain ⟨Y,hy,hm⟩:=(highland_compact p f c).exists_isMaxOn ⟨X,hy⟩ cd.continuousOn
  have hi:0<Y.i:=hy.1.i.lt_of_ne (fun e=>(hc.trans_le hy.2.2).ne' (hy.1.toNorth.escape e.symm))
  have hv:=hy.1.toNorth.valid hi ho hy.2.1
  rcases le_or_gt 0 Y.base.first with he|he
  · exact hv.heat hy.2.1 he
  obtain ⟨Z,hz,ht⟩:=(show Y.Route true from ⟨hv,he⟩).high ho hy (fun h=>hg _ hy.1 hy.2.1 (h.trans (min_le_left ..)))
  exact (ht.not_ge (hm hz)).elim
end Lagoon.Keel
namespace Sheet
variable {a:Sheet}
theorem bears.high (hf:a.bears f) (h:a.Valid) (hi:a.Inner) (hh:a.ashore)
    (ho:(field f).cycles.encard=1) (hs:0≤a.σ 0):HighHeat f ∨ LowHeat f:=by
  rcases le_or_gt 0 a.sign with he|he
  · exact hf.hot hi h he
  rcases hs.eq_or_lt with hs|hs
  · exact (hf.dark ho (show a.Straight from ⟨h,hi,hs.symm⟩).clear).elim
  have hg:a.Site a.v a.u:=⟨h,hi,.inl ⟨rfl,rfl,hs⟩⟩
  have hv:=hg.air (hg.expands hf ho) he
  let e:=a.arm a.v
  let X:Lagoon.Tank:=(a,(e.α,e.d))
  have ht:X.Sail true e:=⟨⟨e.self,rfl,rfl⟩,hg,hv.time.le⟩
  exact (ht.dark hv.time he hh hf).high ho
end Sheet
end Chambers.Sct.Inlet
