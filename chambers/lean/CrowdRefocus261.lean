import CrowdThickness261
/-! Time reversal preserving the sense of rotation. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine Wheel
open SecPair.Base
variable {P : SecPair.Base} {f : Coeff} {t s : ℝ}

def twin (P : SecPair.Base) : SecPair.Base := ((-P.x,P.u),(-P.r,P.v))
def counterSpin (f : Coeff) := -reflect f
theorem twin_a (P : SecPair.Base) : (twin P).a=P.a := by unfold twin a SecWeak.A x u r v;ring
theorem twin_d (P : SecPair.Base) : (twin P).d= -P.d := by unfold twin d x r;ring
theorem twin_first (P : SecPair.Base) : (twin P).first= -P.first := by
  rw [first_formula,first_formula,twin_a];unfold coef twin x u r;ring
theorem twin_W (P : SecPair.Base) : (twin P).W=counterSpin P.W := by
  unfold W;rw [twin_a,twin_d]
  ext i;fin_cases i <;> simp [SecWeak.S,counterSpin,reflect,twin,x,u,r,v,h,SecWeak.H];ring
theorem Lobe.twin (w : Lobe P) : Lobe (Crowd.twin P) := by
  refine ⟨?_,by rw [twin_a];exact w.peg,by rw [twin_a];exact w.radial⟩
  change (-P.x)^2<4*P.u
  rw [neg_sq];exact w.definite

theorem counterSpin_vel (f : Coeff) (q : Plane) : vel (counterSpin f) q= -flipY (vel f (flipY q)) := by
  unfold counterSpin
  rw [Node.neg_vel]
  simpa [vel,flipY_twice] using congrArg Neg.neg (reflect_hom f (flipY q) 1)
theorem counterSpin_rotor (h : Rotor f) : Rotor (counterSpin f) := by
  refine ⟨by simp [counterSpin_vel,flipY_zero,h.base],?_⟩
  intro p hp
  have hn : flipY p≠0 := fun he=>hp (by rw [←flipY_twice p,he,flipY_zero])
  rw [show initial (counterSpin f) p=initial f (flipY p) by simp [counterSpin,initial,wedge,jac,reflect,act,flipY];ring]
  exact h.rot _ hn
theorem counterSpin_orbit {K : Set Plane} (h : (field f).PeriodicOrbit K) (hu : FourCycles.Surrounds K 0) :
    ∃G,(field (counterSpin f)).PeriodicOrbit G ∧ FourCycles.Surrounds G 0 := by
  let k := (mirror_push f).conjugacy
  let a := clockChange (reflect f) (-1) (by norm_num)
  have he := FourCycles.Conjugacy.surrounds_map a.map (FourCycles.Conjugacy.surrounds_map k.map hu)
  have hz : k.map 0=0 := by change act _ 0+0=0;simp [act_zero]
  rw [hz] at he
  unfold counterSpin;rw [←neg_one_smul ℝ (reflect f)]
  exact ⟨_,a.periodic (k.periodic h),he⟩

theorem Lobe.across (w : Lobe P) (hs : s∈Ioo 0 (Crowd.twin P).stop) (ht : t∈Ioo 0 P.stop) :
    Turns ((Crowd.twin P).F s) (counterSpin (P.F t)) := by
  intro q
  rw [F,SaddleForm.vel_left,counterSpin_vel,F,SaddleForm.vel_left,twin_W,counterSpin_vel]
  let z := vel P.W (flipY q)
  change act _ (-flipY z)=0 ∧ -flipY (act _ z)=0 ∨ 0<wedge (act _ (-flipY z)) (-flipY (act _ z))
  by_cases hz : z=0
  · left;simp [hz,act_zero,flipY_zero]
  right
  have hp (A : SecPair.Base) : A.stop≤1 := by
    unfold stop; exact (div_le_one (by linarith only [A.positive])).mpr (by linarith only [A.positive])
  have hdiff : 0<s*(1-t)+t*(1-s) := add_pos (mul_pos hs.1 (sub_pos.mpr (ht.2.trans_le (hp _))))
    (mul_pos ht.1 (sub_pos.mpr (hs.2.trans_le (hp _))))
  have hg : SecWeak.Gap 1 P.u (-P.x) := ⟨one_pos,by simpa using w.definite⟩
  rw [show wedge (act ((Crowd.twin P).B s) (-flipY z)) (-flipY (act (P.B t) z))=
    (s*(1-t)+t*(1-s))*SecWeak.D 1 P.u (-P.x) z by simp [wedge,flipY,act,B,Crowd.twin,x,u,SecWeak.D];ring]
  exact mul_pos hdiff (hg.pos hz)
end Chambers.Fence.Crowd

