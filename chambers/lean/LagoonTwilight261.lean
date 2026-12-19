import LagoonExtend261

/-! Every clean simple weak attractor in the inner well
    selects the same positive-trace chamber. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable {a:Sheet} {r i:ℝ}
theorem Straight.dusk (h:a.Straight) (hf:a.aimed f):Dusk f:=by
  have hc:Continuous a.level:=by unfold level;fun_prop
  have hk:=h.inner.overcast h.valid.1
  refine ⟨a.overcast,hk,?_⟩
  refine hf.travel (S:=a.level '' Ioi a.v) (isPreconnected_Ioi.image _ hc.continuousOn) ?_
    ⟨a.w,h.valid.sorted.2.1,rfl⟩ ⟨a.midHeight,hk.1.sorted.2.1,rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  have ht:(a.level x).Inner:=h.inner
  exact (show (a.level x).Straight from ⟨ht.valid h.valid.1 hx,ht,(a.frame_sig _).trans h.cut⟩).clear
theorem Site.subside (h:a.Site r i) (ht:a.atTrace r 0≤0) (hf:a.aimed f):Dusk f:=by
  have hc:Continuous a.level:=by unfold level;fun_prop
  have hs:∀ᶠ x in 𝓝 a.w,(a.level x).aimed f:= (hc.tendsto a.w).eventually hf.near
  rcases h.side with ⟨rfl,rfl,hh⟩|⟨rfl,rfl,hh⟩
  · obtain ⟨x,hx,hx'⟩:=((show ∀ᶠ x in 𝓝[<] a.w,x∈Ioo a.v a.w from Ioo_mem_nhdsLT h.good.sorted.2.1).and
      (hs.filter_mono nhdsWithin_le_nhds)).exists
    rw [a.lift_trace h.good.1.1.ne'] at ht
    have he:=sub_nonpos.mp (nonpos_of_mul_nonpos_right ht (mul_pos (sub_pos.mpr h.pos.2.2) h.good.1.1))
    have hi:(a.level x).Inner:=h.pos
    refine ⟨_,hi.mild h.good.1 hx.1 ?_ (fun _=>hx.2.trans_le he),hx'⟩
    intro hu;rw [frame_sig] at hu;exact (hh.not_ge hu).elim
  obtain ⟨x,hx,hx'⟩:=((show ∀ᶠ x in 𝓝[>] a.w,a.w<x from self_mem_nhdsWithin).and
    (hs.filter_mono nhdsWithin_le_nhds)).exists
  rw [a.cut_lower h.good.1.1.ne'] at ht
  have he:=sub_nonpos.mp (nonpos_of_mul_nonpos_right ht (mul_pos (sub_pos.mpr h.pos.2.1) h.good.1.1))
  have hi:(a.level x).Inner:=h.pos
  refine ⟨_,hi.mild h.good.1 (h.good.sorted.2.1.trans hx) (fun _=>he.trans_lt hx) ?_,hx'⟩
  intro hu;rw [frame_sig] at hu;exact (hh.not_ge hu).elim
theorem Site.put (h:a.Site r i) (ht:0≤a.atTrace r 0):∃X:Lagoon.Tank,∃b:Bool,
    X.Sail b (a.arm r) ∧ X.sheet=a ∧ X.arm b=a.arm r ∧ X.r b=r ∧ X.i b=i:=by
  let c:=a.arm r
  let X:Lagoon.Tank:=(a,(c.α,c.d))
  have hv:0≤c.d:=by
    rw [←h.active] at ht
    exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left ht h.rates.1) h.good.frequency
  rcases h.side with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
  · exact ⟨X,true,⟨⟨c.self,rfl,rfl⟩,h,hv⟩,rfl,rfl,rfl,rfl⟩
  exact ⟨X,false,⟨⟨c.self,rfl,rfl⟩,h,hv⟩,rfl,rfl,rfl,rfl⟩
theorem Site.recede (h:a.Site r i) (ha:a.clear) (hf:a.aimed f):Dusk f:=by
  rcases le_total (a.atTrace r 0) 0 with ht|ht
  · exact h.subside ht hf
  obtain ⟨X,b,hs,hx,he,_,_⟩:=h.put ht
  have hk:X.Stern b (a.arm r) f:=by
    refine ⟨hs,hx.symm ▸ ha,hx.symm ▸ hf,?_,?_,?_⟩
    · rw [←hs.z,he]
    · rw [←hs.d,he]
    rw [←hs.toLock.ell hs.lead.ne',he]
  obtain ⟨p,hp,hf,hh|⟨r,i,hh,ht⟩⟩:=hk.peak h.live (h.sign.mpr ha.2.2.2)
  · exact (show p.Straight from ⟨hp.1,hp.2.1,hh⟩).dusk hf
  exact hh.subside ht.le hf
theorem clear.dusk (h:a.clear) (hf:a.aimed f):Dusk f:=by
  rcases lt_trichotomy (a.σ 0) 0 with hs|hs|hs
  · exact (show a.Site a.u a.v from ⟨h.1,h.2.1,.inr ⟨rfl,rfl,hs⟩⟩).recede h hf
  · exact (show a.Straight from ⟨h.1,h.2.1,hs⟩).dusk hf
  exact (show a.Site a.v a.u from ⟨h.1,h.2.1,.inl ⟨rfl,rfl,hs⟩⟩).recede h hf
end Sheet
end Chambers.Sct.Inlet
