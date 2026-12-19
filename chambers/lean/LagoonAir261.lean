import LagoonQuintic261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon
theorem carry_back (hf:circuit f):circuit (reverse f):=by
  have he:=Chambers.reverse_circuit hf
  rw [neg_one_smul] at he
  exact (reflect_frame _).carry_circuit he
theorem Screen.apart {P:Base} (h:Screen P):Hold.parted P:=by
  open Cut in
  intro p hp he
  by_contra! ht
  have hs:=h.separate p he ht.1 ht.2
  obtain ⟨hl,hr,_⟩:=colors h.pos
  have hh:=mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2)
  have h₁:lo P+hi P=P.d:=by unfold lo hi;ring
  have h₂:lo P*hi P= -P.a:=by
    unfold eigen at hl;linear_combination lo P*h₁-hl
  have he:swirl P.W (1,0) p= -((1-(p.1-lo P*p.2))*(1-(p.1-hi P*p.2))):=by
    rw [fan];linear_combination -(p.1-1)*p.2*h₁+p.2^2*h₂
  rw [he] at hs
  exact (neg_nonpos.mpr hh).not_gt hs
theorem Sec.Live.high {c:Sec} (h:c.Live) (hq:c.q≠0) (hp:Port c.model.W):0<leadResultant c.model.W:=by
  have hh:=hp.lead
  change (if leadResultant c.model.W<0 then _ else 0)=0 at hh
  by_contra! he
  rcases he.eq_or_lt with he|he
  swap
  · rw [ite_eq_left he] at hh;split_ifs at hh;norm_num at hh
  have ht:c.idx≠0:=mul_ne_zero (neg_ne_zero.mpr h.nm) (by positivity)
  have hv:(c.C,c.A-1)≠(0:Plane):=by
    intro e
    have ha:c.A-1=0:=congrArg Prod.snd e
    have hc:c.C=0:=congrArg Prod.fst e
    rw [Sec.C,ha,zero_add] at hc
    exact mul_ne_zero h.na (mul_ne_zero hq ht) hc
  apply hp.hl _ hv
  simp [leadResultant,Binary.resultant,Base.W,SecWeak.S,Sec.model,Base.a,Base.b,Base.d,Base.h] at he
  ext <;> simp [hom,Base.W,SecWeak.S,Sec.model,Base.a,Base.b,Base.d,Base.h] <;>linarith only [he]
end Lagoon
namespace Sheet
variable {a:Sheet} {r i:ℝ}
theorem clear.ashore (h:a.clear):a.ashore:=by
  apply h.1.ashore h.2.1.1
  intro he
  have hv:=Lagoon.carry_back he
  rw [ash,reverse_twice] at hv
  exact h.2.2.1.nocircuit hv
theorem Site.expands (h:a.Site r i) (hf:a.bears f) (ho:(field f).cycles.encard=1):0<a.atTrace r 0:=by
  by_contra! ht
  have hc:Continuous a.level:=by unfold level;fun_prop
  have hs:∀ᶠ x in 𝓝 a.w,(a.level x).bears f:=(hc.tendsto a.w).eventually hf.near
  rcases h.side with ⟨rfl,rfl,hh⟩|⟨rfl,rfl,hh⟩
  · obtain ⟨x,hx,hx'⟩:=((show ∀ᶠ x in 𝓝[<] a.w,x∈Ioo a.v a.w from Ioo_mem_nhdsLT h.good.sorted.2.1).and
      (hs.filter_mono nhdsWithin_le_nhds)).exists
    rw [a.lift_trace h.good.1.1.ne'] at ht
    have he:=sub_nonpos.mp (nonpos_of_mul_nonpos_right ht (mul_pos (sub_pos.mpr h.pos.2.2) h.good.1.1))
    have hi:(a.level x).Inner:=h.pos
    apply hx'.dark ho
    apply Mild.clear (hi.mild h.good.1 hx.1 ?_ (fun _=>hx.2.trans_le he))
    intro hu;rw [frame_sig] at hu;exact (hh.not_ge hu).elim
  obtain ⟨x,hx,hx'⟩:=((show ∀ᶠ x in 𝓝[>] a.w,a.w<x from self_mem_nhdsWithin).and
    (hs.filter_mono nhdsWithin_le_nhds)).exists
  rw [a.cut_lower h.good.1.1.ne'] at ht
  have he:=sub_nonpos.mp (nonpos_of_mul_nonpos_right ht (mul_pos (sub_pos.mpr h.pos.2.1) h.good.1.1))
  have hi:(a.level x).Inner:=h.pos
  apply hx'.dark ho
  apply Mild.clear (hi.mild h.good.1 (h.good.sorted.2.1.trans hx) (fun _=>he.trans_lt hx) ?_)
  intro hu;rw [frame_sig] at hu;exact (hh.not_ge hu).elim
theorem Site.air (h:a.Site r i) (ht:0<a.atTrace r 0) (hn:a.sign<0):Hold.Air (a.arm r).model:=by
  rw [←h.active] at ht
  have he:=pos_of_mul_pos_left (pos_of_mul_pos_left ht h.rates.1.le) h.good.frequency.le
  exact ⟨h.live.high h.good.1.1.ne' h.harbor,h.sign.mpr hn,h.index,he,h.screen.apart⟩
end Sheet
end Chambers.Sct.Inlet
