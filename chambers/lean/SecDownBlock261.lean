import SecSteer261
import SecResTurn261

/-! Downward resonance and its continued angle chart.
Rotation of the velocity commutes with neither chart;
the near-angle comparison only needs strict positivity. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecPair
open Node Node.Elliptic Chambers.Affine Wheel
variable {P : Base} {s t v : ℝ} {f : Coeff}

theorem Base.stays_before (hd : 0<P.d) (hs : tr (P.F s) (peg 1)=0) (ht : t∈Ico 0 s) :
    0<tr (P.F t) (peg 1) := by
  rw [Base.flow] at hs ⊢
  apply pos_of_mul_pos_right _ (ht.1.trans ht.2.le)
  linarith only [congrArg (t*·) hs,mul_pos (sub_pos.mpr ht.2) hd]

theorem Base.flat (hd : P.d=0) (hs : 0<s) (hz : tr (P.F s) (peg 1)=0) : P.endTrace=0 := by
  rw [Base.flow,hd,mul_zero,mul_zero,add_zero,zero_add] at hz
  unfold Base.endTrace
  rw [hd,mul_zero,add_zero]
  exact (mul_eq_zero.mp hz).resolve_left hs.ne'

theorem Base.Valid.cross (w : P.Valid) (hs : s∈w.path.interval) (ht : tr (P.F s) (peg 1)=0) :
    Resonant (P.F s) ∧ 0<Angle.D (P.F s) ∧ Angle.view (P.F s)=P.slice s := by
  have h := w.view ⟨hs.1.le,hs.2⟩
  have he : 0<(P.F s) 7 := by simpa [jac,Base.slice,Slice.f] using h.height
  have h₁ : Resonant (P.F s) :=
    ⟨h.sole,h.other,ht,w.path.trace s hs,h.focus,h.inf,h.lead,he,w.power s⟩
  have h₂ := Angle.on h₁.known (delta_negative (w.infinity s).1 (w.infinity s).2)
  exact ⟨h₁,h₂,Angle.fixed_view h h₁.known⟩

namespace Resonant
variable (h : Resonant f)
include h

theorem project (hd : 0<Angle.D f) :
    let w:=Angle.view f
    0<w.atTime ∧ w.atTime≤w.model.stop ∧ tr (w.model.F w.atTime) (peg 1)=0 ∧
      w.model.d= -(w.c*w.duration)*Angle.K f ∧ 0<w.c*w.duration := by
  let w:=Angle.view f
  have hq : w.Valid := h.slice hd
  have hm : 0<tr w.f 0 := h.mark
  have hv : tr w.f (peg 1)=0 := h.zero
  have ht := hq.start
  rw [hv] at ht
  refine ⟨hq.when hm,?_,by rw [hq.position,hv,mul_zero],?_,mul_pos hq.frame.1 (div_pos hm hq.hz)⟩
  · rcases h.focus.eq_or_lt with he|he
    · exact (hq.node hm he).le
    exact (hq.live hm he).2.le
  change w.model.d= -(w.c*w.duration)*w.slope
  linarith only [ht]

theorem sign (hd : 0<Angle.D f) (hk : Angle.K f<0) : 0<(Angle.view f).model.d := by
  obtain ⟨_,_,_,he,hh⟩ := h.project hd
  rw [he]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos hh) hk

end Resonant

theorem twice_left (f : Coeff) (M A : Matrix2) :
    leftPair (leftPair f M) A=leftPair f (compose A M) := by
  apply pair_inj
  funext z
  rw [leftPair_spec,leftPair_spec,leftPair_spec,act_comp]

theorem Base.Valid.descent (w : P.Valid) (hw : w.path.Works) (hd : 0<P.d)
    (hs : s∈w.path.interval) (hz : tr (P.F s) (peg 1)=0) (ht : 0<t)
    (hc : 0≤Resonant.clear (Resonant.F (P.F s) t))
    (h₁ : 0<Angle.D (Resonant.F (P.F s) t)) :
    let y:=Angle.view (Resonant.F (P.F s) t)
    ∃ v∈Ioo 0 y.atTime, ∀ᶠ Q in 𝓝 y.model,∀ b : Q.Valid,v∉b.path.seen := by
  let f:=P.F s
  let y:=Angle.view (Resonant.F f t)
  have ha : Resonant f := (w.cross hs hz).1
  have hb := ha.stay ht.le hc
  have hy : y.Valid := hb.slice h₁
  obtain ⟨hp,hq,_⟩ := hb.project h₁
  let M:=compose (Resonant.J f t) (P.B s)
  have hm : Ahead M (P.B s) := Ahead.start ha.definite ht (w.norm s).ne'
  have he : y.f=leftPair P.W M := twice_left ..
  have hh := hy.forward
  rw [he] at hh
  exact w.turn_vacant hy.decode.1 hs hp hq (fun u hu => w.no_later hw hd hs.1 hz hu)
    hm hy.direct hy.clock hh

end Chambers.SecPair
