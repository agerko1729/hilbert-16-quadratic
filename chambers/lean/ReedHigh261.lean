import ReedDeck261
import ReedTheLimit261

/-! Constant lower cuts reduce any chamber
    blocked at the trace sheet to arbitrarily
    high damping ratios. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Reed
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
theorem Roof.high (h:Roof f u) (N:ℝ):∃ v∈zone f u,N<v.2.1:=by
  by_contra! hn
  obtain ⟨w,hw⟩:=h.entry
  obtain ⟨hq,hr,hC,_⟩:=h.mode
  have hW:2<w.2.1:=hw.2.tall
  obtain ⟨E,hE⟩:=Wing.uniform hq hr hC (hW.trans_le (hn w hw))
  let M:=min w.2.2.1 (min E (boundE u.1))
  let L(_:ℝ):=M
  have hg:Deck f u w.2.1 L:=⟨h,h.height hw,⟨w,hw,le_rfl,min_le_left ..⟩,
    ⟨N,fun s hs=>hn s hs.1⟩,fun _ _=>continuousAt_const⟩
  obtain ⟨v,a,x,hv,hv',hl,k,ha,hx,hc⟩:=hg.obstructed
  apply hc
  rcases hl.eq_or_lt with hs|hs
  swap;exact .inl (easy continuousAt_const hs)
  have he: u.1=v.1:=(h.skeleton hv.ridge).1
  have hi: v.2.1≤N:=closure_minimal (show zone f u⊆{v:Site|v.2.1≤N} from hn)
    (isClosed_le continuous_snd.fst continuous_const) hv.ridge
  have hd:Dry v:=by
    by_contra hh
    have ht:=(sealed k ha (hW.le.trans hv') hx.1 hh).2
    rw [←he,←hs] at ht
    exact ht.not_ge ((min_le_right ..).trans (min_le_right ..))
  refine .inr ⟨hd,⟨1,?_⟩,fun hh=>?_⟩
  · filter_upwards [eventually_mem_nhdsWithin] with t ht
    change M<v.2.2.1+t*1
    rw [←hs];exact lt_add_of_pos_right _ (mul_pos ht one_pos)
  have ht:=hE _ he.symm k.well hi hh
  rw [←hs] at ht
  exact (ht.not_ge ((min_le_right ..).trans (min_le_left ..))).elim

end Chambers.Sct.Jump.Reed
