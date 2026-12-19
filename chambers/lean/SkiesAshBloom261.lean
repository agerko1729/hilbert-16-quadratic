import SkiesAshHolds261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Ash
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)
open Larch (Bank Proper Sap Grove)

open Chambers.Affine Trine FourCycles.Confinement
variable {w:Data}
theorem turn (h:Rest p) {G:Set Plane} (hc:Binest.Circle (model p) (vertex p) G):
    ∃x,Cross p (vertex p) x:=by
  have hg:=hc.orbit;rw [model_field] at hg
  obtain ⟨u,_,hu,ht⟩:=launches hg hc.around
  exact ⟨_,h.zero,h.pos,disk_return hg hc.around h.zero (horiz p) hu (ht true) _ ⟨hu,le_rfl⟩,
    periodic_fixed hg hc.around h.zero (horiz p) hu (ht true)⟩
theorem bud (h:Rest p) (he:grade p=0):Chambers.Hopf.first (model p) (vertex p)=0:=by
  have ht:=h.first
  rw [←h.grade,he,mul_zero] at ht
  exact (mul_eq_zero.mp ht).resolve_left (pow_pos h.freq_pos _).ne'
theorem seed (h:Rest p) (he:grade p=0) (ht:5<Focused.strength p)
    (hc:Chambers.Hopf.Clean (model p) (vertex p)):PathGerm (Side 2) (tag p):=
  hc.two_germ (bud h he) (h.second (bud h he) (mul_pos_of_neg_of_neg (sub_neg.mpr ht) neg_one_lt_zero))
theorem sense (h:Rest p) (hg:0<grade p):0<Chambers.Hopf.first (model p) (vertex p):=by
  apply pos_of_mul_pos_right _ (pow_pos h.freq_pos 3).le
  rw [h.first,←h.grade];exact mul_pos h.pos hg
theorem bloom (h:Sap v p):PathGerm (Side 2) (tag p):=by
  obtain ⟨w,hw⟩:=h.proper.install
  have hv:=h.outer hw
  obtain ⟨k⟩:=passage hw
  have hu:Chambers.Hopf.SimpleMark (model p) (vertex p):=
    ⟨(evalu ..).symm.trans h.tree.zero,by rw [←field_det,model_field];exact h.tree.positive,
      (Ascend.trace ..).symm.trans h.tree.weak,h.tree.simple h.toGrove.opens,h.tree.toRest.toSun.infinity,
      k.clear hv.safe,Larch.powered hw hv.few.1,sole h.tree h.toGrove.opens⟩
  have hs:sizes (model p) (vertex p)=(1,1):=by
    rw [←k.sizes_same]
    have hh:(field w.f).cycles=(field w.f).nest w.q:=by
      ext G;exact ⟨fun hG=>⟨hG,(field_eval ..).trans hw.h.zn.2.1,wraps hw.h hw.coast.ht _ hG.1⟩,fun h=>h.1⟩
    unfold sizes;rw [hh,show ((field w.f).nest w.q).encard=1 from hv.few.2]
  have hp:=hu.one_germ (mul_neg_of_pos_of_neg (sense h.tree.toRest h.rise) neg_one_lt_zero)
  unfold Chambers.Hopf.grown at hp
  rw [hs,show ((1,1):ℕ∞×ℕ∞)+((↑(1:ℕ):ℕ∞),↑(1:ℕ))=(↑(2:ℕ),↑(2:ℕ)) by ext <;>norm_num] at hp
  exact hp
end Chambers.Skies.Median.Haven.Ash