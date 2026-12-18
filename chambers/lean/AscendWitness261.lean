import AscendRecord261
import AscendAssign261
import AscendOne261
import OuterFull261

/-! Realization inside the attached sector with the total orbit
count and, for single nests, the equilibrium profile recorded. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers
open Chambers.Affine
variable {p : Pairs.Params} {q : Profile}

theorem Pairs.ThirdOrder.attain (h : Pairs.ThirdOrder p q) :
    ∃ x : U, ConnectedComponents.mk x∈Bautin.attached ∧ (field x).cycles.encard=3 ∧ profile x=q := by
  have hx : (jac (Pairs.F p) 0).1.2<0 := by simp [jac,Pairs.F]
  have hz : (Pairs.F p,0)∈Bautin.Cleared :=
    ⟨⟨h.clean.zero,h.clean.trace,h.clean.positive,hx,Pairs.first p,h.second,h.third,
      h.clean.infinite,h.clean.simple⟩,h.clean.nocircuit⟩
  apply Bautin.attains hz
  refine h.gives.mono ?_
  rintro w ⟨hu,ho,hcw,ht,hp,hs⟩
  have hj : (jac w.1 w.2).1.2<0 := by simpa [wedge,act] using hcw (1,0) (by simp)
  have hm : w∈Bautin.Lane :=
    ⟨⟨(occupied_focus ho).1,mul_pos ht zero_lt_one⟩,hu,hj,by rw [hs];norm_num⟩
  exact ⟨hm,congrArg Prod.fst hs,hp⟩

namespace ShiGeometry
theorem attain :
    ∃ x : U, ConnectedComponents.mk x∈Bautin.attached ∧ (field x).cycles.encard=4 ∧ angularTag x=1 := by
  obtain ⟨y,_,hy,_⟩ := realize
  have ht : sizes y 0=(4,3) := congrArg Prod.snd hy
  have hz := Ascend.source_lane y (show 3≤(sizes y 0).2 by rw [ht])
  have ha := Ascend.source_tag y.2.2.1
  exact ⟨display (false,false) y,Ascend.one_reach hz ha,congrArg Prod.fst ht,ha⟩

end ShiGeometry
namespace Opposite
theorem locate_outer {z : Bautin.Mark} (h : Hopf.WithOuter z.1 z.2)
    (h₁ : Hopf.first z.1 z.2=0) (h₂ : Hopf.second z.1 z.2=0) (h₃ : Hopf.third z.1 z.2<0)
    (hj : (jac z.1 z.2).1.2<0) (ha : angularTag z.1=3) :
    ∃ x : U, ConnectedComponents.mk x∈Bautin.attached ∧ (field x).cycles.encard=4 ∧ angularTag x=3 := by
  have hz : z∈Bautin.Cleared :=
    ⟨⟨h.zero,h.trace,h.positive,hj,h₁,h₂,h₃,h.infinite,h.simple⟩,h.nocircuit⟩
  have ht := Hopf.septic (s:=1) h.zero h.trace h.positive h₁ h₂
    (by simpa using h₃)
  have hc : Continuous (fun w : Coeff × Plane => (jac w.1 w.2).1.2) := by unfold jac;fun_prop
  have hm : ∀ᶠ w in 𝓝 z, angularTag w.1=3 :=
    (continuousAt_fst.eventually (Hopf.angular_persists h.infinite)).mono (fun _ hh => hh.trans ha)
  apply Bautin.attains hz
  refine (((h.splitting (n:=2) ht).and_eventually (hm.and (hc.continuousAt.eventually_mem (Iio_mem_nhds hj))))).mono ?_
  rintro w ⟨⟨hw,hu,hs,_⟩,ha,hj⟩
  have hL : w∈Bautin.Lane := ⟨hw,hu,hj,by rw [hs];norm_num⟩
  exact ⟨hL,congrArg Prod.fst hs,ha⟩

theorem attain :
    ∃ x : U, ConnectedComponents.mk x∈Bautin.attached ∧ (field x).cycles.encard=4 ∧ angularTag x=3 := by
  let z := (Offset.form large,mark large large.K)
  have h := large_box.outer large_infinity
  have hj : (jac z.1 z.2).1.2<0 := by
    change (jac (Offset.form large) (mark large large.K)).1.2<0
    simpa [jac,Offset.form] using h.low
  have ha : angularTag z.1=3 := by
    change (if 0<Chambers.delta (Offset.form large) then 3 else 1)=(3:ℕ)
    simp [large_angle]
  exact locate_outer (z:=z) h large_first large_second large_third hj ha

end Opposite
end Chambers
