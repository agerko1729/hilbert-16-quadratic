import DivisorQuintic261
import PairsGate261
import DivisorSelect261

/-! A reflection together with time reversal exchanges the signs of
the divergence and preserves clockwise orientation. -/
open Set Function Filter
noncomputable section
namespace Chambers.Divisor.Quintic
variable {f : Coeff} (P : Quintic)
def dual (f : Coeff) := -(reflect f)

theorem triple_flip (q : Plane) :
    vel (dual f) q = -flipY (vel f (flipY q)) ∧
      tr (dual f) q = -tr f (flipY q) ∧ det (dual f) q = det f (flipY q) := by
  have ha := reflect_hom f (flipY q) 1
  have hb := reflect_tr f (flipY q)
  have hc := reflect_det f (flipY q)
  rw [flipY_twice] at ha hb hc
  rw [dual,Node.neg_vel,Node.neg_tr,Node.neg_det,hb,hc]
  exact ⟨congrArg Neg.neg ha,rfl,rfl⟩

theorem mirrorD (z u : Space) :
    fderiv ℝ (P.U ∘ mirror) z u = fderiv ℝ P.U (mirror z) (mirror u) := by
  rw [fderiv_comp z (P.smooth.differentiable one_ne_zero _) mirror.differentiableAt,
    mirror.fderiv,ContinuousLinearMap.comp_apply]

theorem dual_psi (b : ℝ) (z : Space) :
    psi (dual f) b (P.U ∘ mirror) z = -psi f b P.U (mirror z) := by
  have he : Dulac.tau (dual f) z = -Dulac.tau f (mirror z) := by
    simp [Dulac.tau,dual,reflect,mirror_apply,flipY]; ring
  have hh : mirror (hom (dual f) z.1 z.2,0) = -(hom f (mirror z).1 (mirror z).2,0) := by
    ext <;> simp [hom,dual,reflect,mirror_apply,flipY]; ring
  rw [psi,psi,P.mirrorD,he,hh,map_neg,comp_apply]
  ring

def dualGauge {b : ℝ} (hz : vel f 0 = 0) (ht : tr f 0 = 0) (hb : b ≠ 0)
    (hp : ∀ z, z.1 ≠ 0 → psi f b P.U z < 0) : Gauge (dual f) where
  U := P.U ∘ mirror
  b := b
  dim := 5
  ne := hb
  origin := by rw [(triple_flip 0).1,flipY_zero,hz,flipY_zero,neg_zero]
  weak := by rw [(triple_flip 0).2.1,flipY_zero,ht,neg_zero]
  value := by simp [mirror_apply,flipY_zero,U,top,Cubic.U,Cubic.lin,Cubic.quad,Cubic.top,Quartic.value]
  smooth := P.smooth.comp mirror.contDiff
  euler z := by rw [P.mirrorD,P.euler,comp_apply]
  pos z hn := by
    rw [P.dual_psi,neg_pos]
    apply hp
    intro he
    exact hn (by rw [←flipY_twice z.1,show flipY z.1=0 from he,flipY_zero])

theorem dual_hi (hi : ¬badInfinity f) : ¬badInfinity (dual f) := by
  apply Node.neg_infinity
  rintro ⟨q,hq,ha,hh⟩
  apply hi
  refine ⟨flipY q,fun he => hq (by rw [←flipY_twice q,he,flipY_zero]),?_,?_⟩
  · rw [←reflect_twice f,reflect_ang,ha,neg_zero]
  rcases hh with he|he
  · left; rw [←reflect_twice f,reflect_hom,he,flipY_zero]
  right; rw [←reflect_twice f,reflect_turn,he]

theorem dual_zero {q : Plane} (hz : vel (dual f) q = 0) : vel f (flipY q) = 0 := by
  rw [(triple_flip q).1,neg_eq_zero] at hz
  rw [←flipY_twice (vel f (flipY q)),hz,flipY_zero]

theorem excludes {b : ℝ} (hz : vel f 0 = 0) (ht : tr f 0 = 0)
    (hn : Network.sense f 0 < 0) (hb : b < 0) (he : 0 ≤ -4-5*b)
    (hp : ∀ z, z.1 ≠ 0 → psi f b P.U z < 0)
    (hi : ¬badInfinity f) (hs : SimpleZeros f)
    (ho : ∀ q, vel f q = 0 → tr f q^2 < 4*det f q → q=0)
    {v : Plane} (hv : v ≠ 0) (hr : ∀ w ≥ (0:ℝ), 0 < P.U (v,w)) : ¬circuit f := by
  intro hc
  have hc' : circuit (dual f) := by
    simpa [dual] using reverse_circuit ((reflect_frame f).carry_circuit hc)
  obtain ⟨N⟩ := network_of_circuit hc'
  have hs' : SimpleZeros (dual f) := fun q h => (triple_flip q).2.2.trans_ne (hs _ (dual_zero h))
  have ho' : ∀ q, vel (dual f) q=0 → tr (dual f) q^2 < 4*det (dual f) q → q=0 := by
    intro q hq ht
    rw [(triple_flip q).2.1,(triple_flip q).2.2,neg_sq] at ht
    rw [←flipY_twice q,ho _ (dual_zero hq) ht,flipY_zero]
  have ht' : Network.sense (dual f) 0 < 0 := by
    simpa [Network.sense,Affine.jac,dual,reflect] using hn
  let C := P.dualGauge hz ht hb.ne hp
  refine C.no_pivot' (N.pivot_of_one (dual_hi hi) hs' ho') ht' ?_ ?_ hb he (v:=flipY v) ?_ ?_
  · intro k hk z
    change 0 < P.U (mirror (k • z)) ↔ 0 < P.U (mirror z)
    rw [map_smul,P.scales,mul_pos_iff_of_pos_left (pow_pos hk _)]
  · simp [C,dualGauge,mirror_apply,flipY_zero,U,top,Cubic.U,Cubic.lin,Cubic.quad,Cubic.top,Quartic.value]
  · intro h; exact hv (by rw [←flipY_twice v,h,flipY_zero])
  intro w hw
  change 0 < P.U (flipY (flipY v),w)
  rw [flipY_twice]
  exact hr w hw

end Chambers.Divisor.Quintic

namespace Chambers.Pairs
open Divisor
variable {p : Params} {S A B : Set ℝ}

theorem Table.clean5 (t : Table p S A B) (hi : ¬badInfinity (F p)) (C : Quintic)
    {b : ℝ} (hb : b ≠ 0) (hp : ∀ z, z.1 ≠ 0 → psi (F p) b C.U z < 0)
    {v : Plane} (hv : v ≠ 0) (hr : ∀ w ≥ (0:ℝ), 0 < C.U (v,w))
    (h : leadingTag (F p) ≠ 2 ∨ -3 ≤ 5*b ∨
      (b < 0 ∧ 0 ≤ -4-5*b ∧ ∀ r ∈ A ∪ B, 0 ≤ W p r)) : Hopf.Clean (F p) 0 := by
  obtain ⟨hz,ht,hd,_⟩ := origin p
  let D := C.gauge hz ht hb hp
  have h₀ : Nonempty (Test (F p) 0) := by
    refine ⟨D.test (s:=-1) (by norm_num) hv ?_⟩
    simpa [D,Quintic.gauge] using C.ray hr
  rcases h with h | h | ⟨hn,he,hs⟩
  · exact t.clean hi h₀ D fun N => N.interior hi h
  · exact t.clean hi h₀ D fun _ => D.inside (D.poles (show -3 ≤ b*5 by rwa [mul_comm]))
  have ha : Network.sense (F p) 0 < 0 := by simp [Network.sense,Affine.jac,F]
  refine ⟨hz,by rw [hd]; norm_num,ht,t.simple,hi,
    C.excludes hz ht ha hn he hp hi t.simple (t.nodal hs) hv hr,?_,fun _ h _ h' => D.only h h'⟩
  exact fun _ _ hc => Divisor.no_orbit (t.controls h₀) (Zeros.finite (leading_of_good_infinity hi) t.simple) hc

end Chambers.Pairs
