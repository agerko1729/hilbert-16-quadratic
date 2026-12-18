import SecUpPath261

/-! Coverage by the two transverse sectors without
any hypothesis on the initial or final saddle trace. -/
open Set
noncomputable section
namespace Chambers.SecPair
open Wheel Chambers.Affine
variable {P : Base} {f : Coeff} {s t : ℝ}

theorem Base.Valid.ascend (w : P.Valid) (h : P.Carry f) (hd : P.d<0)
    (hs : s∈w.path.interval) (hz : tr (P.F s) (peg 1)=0) (ht : w.path.Ok t) (hu : s<t) :
    Face.reaches f := by
  obtain ⟨hr,hδ,hv⟩ := w.cross hs hz
  have he : (Angle.view (P.F s)).model=P := by rw [hv,w.invert ⟨hs.1.le,hs.2⟩]
  have hp := hr.project hδ
  have hk : (Angle.view (P.F s)).model.d<0 := by rw [he];exact hd
  rw [hp.2.2.2.1] at hk
  have hq : Up.Root (P.F s) := by
    refine ⟨hr,?_,hδ,pos_of_mul_neg_right hk (neg_nonpos.mpr hp.2.2.2.2.le)⟩
    unfold Resonant.clear
    rw [P.test]
    nlinarith only [P.scale hs.2,mul_nonneg hs.1.le P.positive]
  have h₀ : Up.Holds (P.F s) := by
    obtain ⟨_,_,_,v,y,K,_,b,_,hk,_⟩ := ht
    have hi := w.rising (hu.trans hk)
    exact ⟨K,P.F v,K,b.guard,Subset.rfl,hi.enters b.regular,hi.pull b.guard b.regular⟩
  exact hq.promote h₀ (by rw [he];exact h)

theorem Base.Carry.all (h : P.Carry f) : Face.reaches f := by
  rcases lt_or_ge P.d 0 with hd|hd
  swap;exact h.nonnegative hd
  obtain ⟨w,t,ht⟩ := h.ready
  let T:=fun u=>tr (P.F u) (peg 1)
  have hc : Continuous T := by unfold T;simp only [P.flow];fun_prop
  have hm : T 0<0 := by simpa [T,P.flow] using hd
  have hv : 0<T t := ht.positive
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc ht.valid.1.le hc.continuousOn ⟨hm.le,hv.le⟩
  have hl : 0<s := hs.1.lt_of_ne (by rintro rfl;exact hm.ne he)
  have hu : s<t := hs.2.lt_of_ne (by rintro rfl;exact hv.ne' he)
  exact w.ascend h hd ⟨hl,hu.trans ht.valid.2⟩ he ht hu

theorem covers (hf : f∈U) (hh : Node.Source f 0) (hr : Rotor f) (h₂ : (sizes f 0).2=2)
    (hl : leadingTag f=0) (ha : angularTag f=1) : Face.reaches f :=
  (coverage hf hh hr h₂ hl ha).choose_spec.all

end Chambers.SecPair
