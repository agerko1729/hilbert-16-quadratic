import LagoonKnots261

/-! The horizontal square in the lower well either reaches
    the simple focus boundary or the finite passive collision. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Sec
structure Reef (c:Sec) (i:ℝ) (f:Coeff):Prop where
  live:c.Live
  q:c.q∈Ioo 0 1
  low:c.r<1
  high:1 < i
  rate:0<c.d
  roots:c.Roots i i
  cut:1-c.r<(i-1)*(c.q+(1-c.q)*c.r)
  sign:c.model.first≤0
  shadow:(Keel.of c).fringe false f
end Lagoon.Sec
namespace Lagoon.Tank
variable {X:Tank} {c:Sec}
structure Wind (X:Tank) (c:Sec) (f:Coeff):Prop extends X.Sail false c where
  lower:X.r false≤c.r
  speed:c.d≤X.d
  sign:X.sheet.sign<0
  shore:X.sheet.ashore
  bears:X.sheet.bears f
def frame (c:Sec):Set Tank:=
   ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ (Icc 0 (4/c.q) ×ˢ Icc 0 (4/c.q))) ×ˢ
      (Icc 0 (height c) ×ˢ Icc 0 (|c.I| *Real.sqrt (height c)))
theorem Sail.in_frame (h:X.Sail false c):X∈frame c:=by
  have hp:=h.site.pos
  have ht:=h.site.good
  have hq:c.q∈Ioo 0 1:=h.q ▸ ht.1
  have hz:0<X.z:=pos_of_mul_pos_left (h.rope.rad.trans_gt (sub_pos.mpr hp.2.1)) ht.frequency.le
  have ha:X.w≤4/c.q:=by
    have he:=h.rope.rate
    change X.d*X.sheet.u=X.z*((1+2*c.q)*X.sheet.u+X.sheet.B) at he
    have hh:=nonneg_of_mul_nonneg_right (he ▸ mul_nonneg h.d0 hp.1.le) hz
    unfold Sheet.B at hh
    rw [h.q] at hh
    apply (le_div_iff₀ hq.1).mpr
    change X.sheet.w*c.q≤4
    linarith only [hh,hq.2,hp.2.1,mul_neg_of_pos_of_neg hq.1 (sub_neg.mpr ht.sorted.1)]
  have hb:0≤c.κ:=by
    have hn:X.L c<0:=neg_of_mul_neg_right (h.rope.idx.trans_lt
      (mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr hp.2.1)) (by positivity))) hp.1.le
    have he: X.d*X.z-c.κ<0:=by simpa [L] using (div_lt_iff₀ h.lead).mp hn
    linarith only [he,mul_nonneg h.d0 hz.le]
  have hc:X.d≤|c.I| *Real.sqrt (height c):=calc
    _≤c.I*Real.sqrt (1+X.z^2):=by linarith only [h.rope.index,mul_nonneg hb hz.le]
    _≤_:=mul_le_mul (le_abs_self _) (Real.sqrt_le_sqrt (by linarith only [h.high])) (Real.sqrt_nonneg _) (abs_nonneg _)
  exact ⟨⟨⟨⟨ht.1.1.le,ht.1.2.le⟩,hp.1.le,hp.2.1.le⟩,⟨(one_pos.trans hp.2.2).le,ht.sorted.2.1.le.trans ha⟩,
    (one_pos.trans h.site.hw).le,ha⟩,⟨hz.le,by change X.z≤_;linarith only [h.high,sq_nonneg (X.z-1),hz]⟩,h.d0,hc⟩
theorem wind_compact:IsCompact (closure {X:Tank|X.Wind c f}):=by
  have hk:IsCompact (frame c):=((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)).prod (isCompact_Icc.prod isCompact_Icc)
  exact hk.of_isClosed_subset isClosed_closure (closure_minimal (fun _ h=>h.toSail.in_frame) hk.isClosed)
theorem wind_of {X:Keel} (h:X.dark false f) (he:X.Q=c.q) (hk:X.κ=c.κ) (hu:X.I=c.I)
    (hr:X.r≤c.r) (hd:c.d≤X.d):(X.decode false).Wind c f:=by
  let e:=(X.decode false).arm false
  have hg:=h.1.sail
  have hj:Keel.of e=X:=h.1.back
  have hq:e.q=X.Q:=rfl
  have hv:c.Fiber e:=⟨hq.trans he,(congrArg Keel.κ hj).trans hk,(congrArg Keel.I hj).trans hu⟩
  have ht:=h.1.2.1.sign.mp (h.1.base_eq.symm ▸ h.2.1)
  exact ⟨⟨⟨hv,hg.z,hg.d⟩,hg.site,hg.d0⟩,hr,hd,ht,h.2.2.1,h.2.2.2⟩
theorem Wind.out (h:X.Wind c f) (ho:(field f).cycles.encard=1) (hr:c.r<1) (ht:0<c.d):
    Sheet.HighHeat f ∨ Sheet.LowHeat f ∨ ∃ e:Sec,∃ i,e.Reef i f:=by
  obtain ⟨Y,hy,hm⟩:=(wind_compact (c:=c) (f:=f)).exists_isMaxOn ⟨X,subset_closure h⟩ cd.continuousOn
  have hf:∃ᶠ Z in 𝓝 Y,Z.Wind c f:=mem_closure_iff_frequently.mp hy
  have hw:=Rope.limit (hf.mono fun _ he=>he.toSail.rope)
  have hq:c.q∈Ioo 0 1:=h.toSail.q ▸ h.site.good.1
  have h₁:Y.r false≤c.r:=persist_le (cr false) continuous_const (hf.mono fun _ h=>h.lower)
  have hd:c.d≤Y.d:=h.speed.trans (hm (subset_closure h))
  have h₂:=ht.trans_le hd
  have hp:=h.toSail.lead
  have hn: Y.ell c≤0:=persist_le (ce c) continuous_const (hf.mono fun _ h=>
    (h.toSail.toLock.ell hp.ne').symm.trans_le (h.site.sign.mpr h.sign).le)
  have h₃:=h₁.trans_lt hr
  let e:=Y.arm false
  have he:=hw.lock h₃.ne hp.ne'
  have hl:=hw.live h₃.ne
  have h₄:1<Y.i false:=lt_of_le_of_ne hw.high (hw.distinct h₃.ne).1.symm
  have hb:(Y.map false).fringe false f:=by
    have hc:ContinuousAt (fun X:Tank=>X.map false) Y:=hl.ckeel.comp_of_eq ((carm false).continuousAt (x:=Y)) rfl
    exact hc.tendsto.frequently (hf.mono fun _ h=>h.toSail.dark (ht.trans_le h.speed) h.sign h.shore h.bears)
  by_cases hi:Y.i false=Y.w
  · have hs:=hw.cross h₃.ne hq hi (hf.mono fun _ h=>h.toSail)
    rw [Sheet.sigma] at hs
    exact .inr (.inr ⟨e,_,hl,(show e.q=c.q from hw.q).symm ▸ hq,h₃,h₄,h₂.trans_eq he.d.symm,
      hi.symm ▸ hw.roots he,sub_neg.mp hs,(he.ell hp.ne').trans_le hn,hb⟩)
  obtain ⟨hv,hu⟩:=hw.valid hq h₃.ne (one_pos.trans h₄).ne' hi
  have hs:Y.sheet.σ 0≠0:=by
    intro h₀
    have hc:Sheet.Straight Y.sheet:=⟨hv,hu,h₀⟩
    have hrel:∃ᶠ a:Sheet in 𝓝 Y.sheet,a.ashore ∧ a.bears f:=(csh.tendsto Y).frequently (hf.mono fun _ h=>⟨h.shore,h.bears⟩)
    exact (Sheet.bears.limit hc.clear.ashore hrel).dark ho hc.clear
  have hy:Y.Sail false c:=⟨he,hw.site hv hu hs,hw.d⟩
  have ha:=hy.vmap h₂
  rcases le_or_gt 0 (Y.map false).base.first with hk|hk
  · rcases ha.heat hb hk with hh|hh;exact .inl hh;exact .inr (.inl hh)
  obtain ⟨u,_,hw⟩:=(show (Y.map false).Route false from ⟨ha,hk⟩).oar ho hb
  obtain ⟨t,hf,hq,hk,hi,hd',hr'⟩:=hw.exists
  have heq:(Y.map false).Q=c.q:=hl.from_q.trans he.fiber.1
  have hdd:Y.d<(u t).d:=he.d.symm.trans_lt hd'
  have hrr:(u t).r≤c.r:=hr'.le.trans (hl.from_r.trans_le h₁)
  have hh:=wind_of hf (hq.trans heq) (hk.trans he.fiber.2.1) (hi.trans he.fiber.2.2) hrr (hd.trans hdd.le)
  exact (hdd.not_ge (hm (subset_closure hh))).elim
end Lagoon.Tank
end Chambers.Sct.Inlet
