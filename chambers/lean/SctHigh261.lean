import SctLightMotion261

/-! Every signed-sink singleton with middle index above
    one third joins the matched component. A secant
    displacement avoids the low-index resonance during
    the climb when the saddle parameter is large. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Base
open SecWeak.Contact (Variation)
open Node.Elliptic (Related)
variable {P Q : Base} {t s : ℝ} {f : Coeff}

def level (P : Base) (s : ℝ) := RawBase.lift (P.stripe s).1
theorem Valid.level (v : P.Valid) (hs : 0≤s) (hw : (P.stripe s).workable) : (P.level s).Valid := by
  rcases hs.eq_or_lt with rfl|hs
  · rw [Base.level,stripe_zero,v.lift];exact v
  let Q := P.stripe s
  have hq : 0<RawBase.poly Q.1 0 := by
    change 0<Q.cubic 0;simpa [cubic] using sub_pos.mpr hw.2.2.1
  have ht : RawBase.poly Q.1 P.z<0 := by
    have he := v.zero;unfold cubic at he
    change P.z^3-(P.d+3*s)*P.z^2+(1+(P.b+s)-(P.a-2*s))*P.z+((P.h-4*s)-(P.d+3*s))<0
    linarith only [he,mul_pos hs (show 0<3*P.z^2-3*P.z+7 by nlinarith only [sq_nonneg (P.z-1/2)])]
  obtain ⟨u,hu,h⟩ := RawBase.descend v.pos hq ht
  have hg : SecWeak.Gap Q.a Q.b (-Q.h) := ⟨hw.1.1,by rw [neg_sq];exact hw.1.2⟩
  change (RawBase.lift Q.1).Valid
  exact h.valid hu.1 hg

theorem Valid.route (v : P.Valid) (hf : P.first<0) : Constrict.Route P.op.W := by
  have he := v.shallowAt hf.le (fun h => hf.ne h.1)
  have h := v.loose.op.back (t:=0) (neg_neg_of_pos v.pos)
    ⟨le_rfl,by rw [op_stop];exact v.size _⟩ (by rw [op_op,neg_zero];exact he)
  rwa [start] at h

theorem affordable.clears (h : P.affordable) (v : P.Valid) (hd : 0≤P.d) (ha : 3*P.b+6≤P.a)
    (he : Related f P.op.W ∧ Constrict.Stored P.op.W) : negativeAccess f := by
  have hu : 0≤P.excess := by unfold excess;linarith only [ha]
  obtain ⟨s,hs,hk⟩ := h.beyond v hd hu
  have hs' := hu.trans hs.le
  have hroad : P.change.Road s := by
    refine ⟨hs',fun t ht => ?_⟩
    have hw := hk _ ht
    refine ⟨fun p => ?_,?_⟩
    · rw [reaction]
      by_cases he : p=0
      · simp [he,SecWeak.D]
      exact (hw.2.2.2.pos he).le
    rw [Variation.ok,P.change_A]
    exact hw.1
  have hreq : ∀ t∈Icc 0 s,Constrict.Route (P.change.model t (P.change.D t)) := by
    intro t ht
    rw [P.change_model]
    exact (v.level ht.1 (hk _ ht)).route (hk _ ht).2.1
  have h' : P.change.model 0 (P.change.D 0)=P.op.W := by rw [P.change_model,stripe_zero]
  rw [←h'] at he
  have hh := Constrict.through hroad hreq he
  rw [P.change_model] at hh
  have hlev := (v.level hs' (hk _ (right_mem_Icc.mpr hs'))).loose.op
  have hl : (P.level s).op.a<3*(P.level s).op.b+6 := by
    change P.a-2*s<3*(P.b+s)+6
    unfold excess at hs;linarith only [hs]
  exact hlev.cross (neg_neg_of_pos (v.level hs' (hk _ (right_mem_Icc.mpr hs'))).pos) hh (hlev.small hl)

theorem Loose.high_stored (v : P.Loose) (hz : P.z<0) (hq : P.k<3*P.w)
    (he : Related f P.W ∧ Constrict.Stored P.W) : negativeAccess f := by
  rcases lt_or_ge P.a (3*P.b+6) with ha|ha
  · exact v.cross hz he (v.small ha)
  have hd := neg_nonneg.mpr (v.peg_sign hz he.2.trap)
  have hr := v.op.valid (neg_pos.mpr hz)
  have hh := hr.budget hd ha (by rw [P.op_k,P.op_w];exact hq)
  exact hh.clears hr hd ha (by rw [P.op_op];exact he)

theorem backCarry.high (h : P.backCarry f) (hq : 1/3<P.index)
    (ho : (field f).cycles.encard=1) : negativeAccess f := by
  obtain ⟨v,hz,t,ht,hj,_⟩ := h
  have hr := v.op.valid (neg_pos.mpr hz)
  have hk : 0<P.k := P.op_k ▸ hr.slope
  rw [index,lt_div_iff₀ hk] at hq
  have hv : P.k<3*P.w := by linarith only [hq]
  have hm : P.op.openBack := .inl (by rw [P.op_k,P.op_w];exact hv)
  exact v.high_stored hz hv (v.contract hz ht (fun s hs => hr.shallow hm (neg_nonpos.mpr hs.1)) hj ho)

end Chambers.Sct.Base

namespace Chambers.Sct
open Chambers.Affine
variable {f : Coeff} {c : RChart} {u : Plane} {A : Matrix2}

theorem Range.high_single (hc : Range c) (hy : 0<u.2) (hp : Pushes A u (reverse f) (Perturb.coefficients c.field))
    (hd : 0<determinant A) (hf : f∈U) (hs : Node.Source f 0) (ho : sizes f 0=(1,1))
    (hq : 1/3<c.q) : Base.negativeAccess f := by
  have hm := occupied_iff.mpr (show (sizes f 0).2≠0 by rw [ho];exact one_ne_zero)
  obtain ⟨P,t,ht,v,hz,he,hj,h⟩ := hc.backward hy hp hd hf ⟨hs.1,hs.2.1,hs.2.2.2⟩ hm hs.2.2.1
  exact (show P.backCarry f from ⟨v,hz,t,ht,hj,h⟩).high (hq.trans_eq he.symm) (congrArg Prod.fst ho)

end Chambers.Sct
