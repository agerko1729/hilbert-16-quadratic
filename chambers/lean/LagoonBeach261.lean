import LagoonBar261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Bar
def readout (X:Keel):Bar:=read X.r X.z X.i X.w
variable {e:Sec} {i w:ℝ}
theorem readM (he:e.Roots i w) (hv:e.Live) (hi:1 < i) (hw:1<w):
    (read e.r e.α i w).M=e.q*(1-e.r):=by
  unfold M m n read
  dsimp only
  field_simp [hv.na,sub_ne_zero.mpr hi.ne',sub_ne_zero.mpr hw.ne']
  linear_combination -(1-e.r)*he.1
theorem readD (he:e.Roots i w) (hv:e.Live) (hi:1 < i) (hw:1<w):
    (read e.r e.α i w).D=e.d:=by
  rw [D,readM he hv hi hw]
  unfold r z m n read
  dsimp only
  field_simp [hv.1.ne',hv.na,sub_ne_zero.mpr hi.ne',sub_ne_zero.mpr hw.ne']
  linear_combination (i+w-2)*he.1-e.α*(i-1)*(w-1)*he.2
theorem read_clear (h:e.Roots i w) (hv:e.Live) (hl:e.r<1) (hq:e.q∈Ioo 0 1) (hi:1 < i) (hw:1<w)
    (ht:1-e.r<(i-1)*(e.q+(1-e.q)*e.r)):(read e.r e.α i w).Clearance:=by
  have hz:0<e.α:=div_pos (sub_pos.mpr hl) hv.2.2
  refine ⟨hv.1,hl,hz,?_,?_⟩
  · rw [readM h hv hi hw];exact mul_lt_of_lt_one_left (sub_pos.mpr hl) hq.2
  rw [readM h hv hi hw]
  change e.α*((1-e.r)/(e.α*(i-1)))<e.r+e.q*(1-e.r)
  rw [←mul_div_assoc,mul_div_mul_left _ _ hz.ne',div_lt_iff₀ (sub_pos.mpr hi)]
  linarith only [ht]
theorem read_field (he:e.Roots i w) (hv:e.Live) (hi:1 < i) (hw:1<w):
    (read e.r e.α i w).base=e.model:=
  model hv rfl rfl (readD he hv hi hw).symm (readM he hv hi hw).symm
theorem read_sheet (he:e.Roots i w) (hv:e.Live) (hi:1 < i) (hw:1<w):
    (read e.r e.α i w).sheet=((e.q,e.r),(i,w)):=by
  unfold sheet q
  rw [readM he hv hi hw]
  unfold pole r z m n read;dsimp only
  apply Prod.ext <;>apply Prod.ext <;>dsimp only <;>field_simp [hv.na,sub_ne_zero.mpr hv.2.1.symm,sub_ne_zero.mpr hi.ne',sub_ne_zero.mpr hw.ne']<;>ring
theorem valid_read {X:Keel} (h:X.dark false f):(readout X).state f:=by
  let Y:=X.decode false
  let e:=Y.arm false
  have hk:=h.1.2.1
  have hv:e.Live:=hk.live
  have hr:e.r=X.r:=rfl
  have hz:e.α=X.z:=congrArg Keel.z h.1.back
  have hs:e.Roots X.i X.w:=hk.roots
  have hh:1<X.i:=hk.pos.2.2
  have hi:X.i<X.w:=hk.good.sorted.2.1
  have hy:=hh.trans hi
  have he:1-e.r<(X.i-1)*(e.q+(1-e.q)*e.r):=by
    have ha:Y.sheet.σ 0<0:=neg_of_mul_pos_right ((Y.signs false).mp hk).2.2 (sub_nonpos.mpr hk.good.sorted.1.le)
    rw [Sheet.sigma] at ha;exact sub_neg.mp ha
  have ht:=read_clear hs hv hk.pos.2.1 hk.good.1 hh hy he
  have h₁:0<e.α:=ht.z
  have h₂:0<1-e.r:=sub_pos.mpr ht.low
  have h₃:0<X.i-1:=sub_pos.mpr hh
  have h₄:0<X.w-1:=sub_pos.mpr hy
  unfold readout;rw [←hr,←hz]
  refine ⟨⟨ht,div_pos h₂ (mul_pos h₁ h₄),?_⟩,?_⟩
  · unfold m n read;dsimp only;gcongr
  rw [read_field hs hv hh hy,read_sheet hs hv hh hy,show e.model=X.base from h.1.base_eq]
  exact h.2
theorem wall_read (h:e.Reef i f):let Y:=read e.r e.α i i
    Y.Clearance ∧ 0<Y.m ∧ Y.m=Y.n ∧ 0<Y.D ∧ Y.base.first≤0 ∧ Y.edge f:=by
  intro Y
  have hv:=h.live
  have hp:=h.high
  have ht:=read_clear h.roots hv h.low h.q hp hp h.cut
  refine ⟨ht,div_pos (sub_pos.mpr h.low) (mul_pos ht.z (sub_pos.mpr hp)),rfl,
    h.rate.trans_eq (readD h.roots hv hp hp).symm,(congrArg Base.first (read_field h.roots hv hp hp)).trans_le h.sign,?_⟩
  let X:=Keel.of e
  obtain ⟨hu,hv'⟩:=hv.parts h.roots h.q.1.ne'
  have hg:X.gap=0:=by unfold Keel.gap X;rw [hu,hv'];ring
  have hi:X.i=i:=by rw [Keel.i,hg,Real.sqrt_zero,show X.S=i+i from hu];ring
  have hw:X.w=i:=by rw [Keel.w,hg,Real.sqrt_zero,show X.S=i+i from hu];ring
  have ha:readout X=Y:=by rw [readout,hi,hw,show X.r=e.r from hv.from_r];rfl
  have hb:ContinuousAt readout X:=by
    have hn:X.L≠0:=(Keel.fromL e).trans_ne hv.idx_ne
    have hj:1+X.z^2-X.L≠0:=hv.from_den
    have hq:X.Q≠0:=hv.from_q.trans_ne h.q.1.ne'
    have hz:X.z≠0:=hv.na
    have hu:=mul_ne_zero hq (pow_ne_zero 2 hz)
    have hr:ContinuousAt Keel.r X:=by unfold Keel.r;fun_prop
    have hc:ContinuousAt Keel.Q X:=by unfold Keel.Q;fun_prop
    have hi':ContinuousAt Keel.i X:=by unfold Keel.i Keel.gap Keel.S Keel.J;fun_prop
    have hw':ContinuousAt Keel.w X:=by unfold Keel.w Keel.gap Keel.S Keel.J;fun_prop
    have he:=mul_ne_zero hz (sub_ne_zero.mpr (hi.trans_ne hp.ne'))
    have hj:=mul_ne_zero hz (sub_ne_zero.mpr (hw.trans_ne hp.ne'))
    unfold readout read;fun_prop
  exact (show Tendsto readout (𝓝 X) (𝓝 Y) from ha ▸ hb.tendsto).frequently (h.shadow.mono fun _ h=>valid_read h)
end Lagoon.Bar
end Chambers.Sct.Inlet
