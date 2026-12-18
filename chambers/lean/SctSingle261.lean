import SctSeal261
import SctSides261

/-! One-cycle reduction to a clean cubic weak attractor
    on the signed secant section. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct
open Wheel Chambers.Affine
open Node.Elliptic (Related Trap)
variable {P : Base} {f : Coeff} {t : ℝ}

namespace Base
def Pure (P : Base) := P.Valid ∧ Hopf.Clean P.W 0 ∧ P.first<0
def accessible (f : Coeff) := ∃ P : Base, P.Pure ∧ Hopf.approaches f P.W

theorem Pure.available (h : P.Pure) : Hopf.available P.W :=
  Node.Elliptic.clean_available h.2.1 (P.value.trans_lt h.2.2)

theorem Valid.inside (v : P.Valid) (ht : t∈Ico 0 (P.stop 0)) : Entry (P.F 0 t) := by
  refine ⟨v.sole le_rfl t,v.rotor ht,?_,v.sector ht.1⟩
  rw [mark];exact mul_nonneg ht.1 (by positivity)

theorem Valid.enter (v : P.Valid) : Entry P.W := by
  rw [←P.start 0];exact v.inside ⟨le_rfl,v.size 0⟩

theorem Valid.beginning (v : P.Valid) (ht : t∈Ioo 0 (P.stop 0)) (hj : JoinedIn U f (P.F 0 t))
    (ho : (field f).cycles.encard=1) : Related f P.W ∧ Sealed P.W := by
  have h := v.inside ⟨ht.1.le,ht.2⟩
  have hu := hj.target_mem
  have hn := Node.Elliptic.one_at hj h.sole ho
  have hr := regular_forced hu h.sole.1 (hn.trans_ne one_ne_zero)
  have ha : Sealed (P.F 0 t) :=
    ⟨h,fun he => (regular_iff _).mp hu (.inr (.inr (.inr he))),Sct.trapped hr h.rotor h.sole.2.1⟩
  have hh : Related f (P.F 0 t) := (Duet.Hyper.near_join hu).mono fun _ h _ _ => hj.trans h
  rw [←P.start 0]
  apply continue_path ha hh ho (isPreconnected_Icc.image _ (P.continuousF 0).continuousOn)
    (mem_image_of_mem _ (right_mem_Icc.mpr ht.1.le)) (mem_image_of_mem _ (left_mem_Icc.mpr ht.1.le))
  rintro _ ⟨s,hs,rfl⟩
  exact ⟨v.inside ⟨hs.1,hs.2.trans_lt ht.2⟩,P.advance hs.2⟩

theorem Valid.down (v : P.Valid) (hc : P.tail t) (ht : t≤P.d) (hg : Sealed P.W)
    (hf : Related f P.W) (ho : (field f).cycles.encard=1) : Related f (P.lower t).W ∧ Sealed (P.lower t).W := by
  let F := fun u => (P.lower u).W
  have hh : ContinuousOn F (Icc t P.d) := contW.comp_continuousOn (hc.cont v)
  have he := mem_image_of_mem F (right_mem_Icc.mpr ht)
  rw [show F P.d=P.W from rfl] at he
  apply continue_path hg hf ho (isPreconnected_Icc.image _ hh) he (mem_image_of_mem F (left_mem_Icc.mpr ht))
  rintro _ ⟨s,hs,rfl⟩
  exact ⟨(hc.descend v hs).enter,v.gap.turn (neg_le_neg hs.2)⟩

theorem Valid.pure (v : P.Valid) (he : Related f P.W) (hg : Sealed P.W)
    (ho : (field f).cycles.encard=1) (hf : P.first<0) : P.Pure :=
  ⟨v,hg.clean he ho (SecWeak.origin ..).2.1 (P.value.trans_lt hf),hf⟩

theorem Valid.ready (v : P.Valid) (ht : t∈Ioo 0 (P.stop 0)) (hj : JoinedIn U f (P.F 0 t))
    (ho : (field f).cycles.encard=1) : accessible f := by
  obtain ⟨he,hg⟩ := v.beginning ht hj ho
  rcases le_or_gt P.d 0 with hd|hd
  · have hv := v.pure he hg ho (v.negative hd)
    exact ⟨P,hv,he.approaches hv.available⟩
  obtain ⟨s,hs,htail,hf⟩ := v.recede hg.trap hd
  obtain ⟨he,hg⟩ := v.down htail hs.2 hg he ho
  have hv := (htail.valid v hs.2).1.pure he hg ho hf
  exact ⟨_,hv,he.approaches hv.available⟩

end Base

theorem Positive.single (h : Positive f) (hf : f∈U) (hs : Node.Source f 0)
    (hl : leadingTag f=0) (ho : (sizes f 0)=(1,1)) : Base.accessible f := by
  obtain ⟨A,u,c,hd,hp,hc,hy⟩ := h
  obtain ⟨P,t,hv,hr,hj,_⟩ := hc.positive hy hp hd hf ⟨hs.1,hs.2.1,hs.2.2.2⟩
    (occupied_iff.mpr (by rw [ho];exact one_ne_zero)) hl hs.2.2.1
  exact hr.ready hv hj (congrArg Prod.fst ho)

end Chambers.Sct
