import WheelPull261
import WheelEnclosed261

/-! A rotation which fixes the equilibria traps motion inside
an old periodic orbit. An intermediate rotation with a tiny
positive radial perturbation points strictly outwards on a
later guard, including its stationary vertices. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f g : Coeff} {K : Set Plane} {p : Plane} {t d : ℝ}

def Turns (f g : Coeff) := ∀ p, vel f p=0 ∧ vel g p=0 ∨ 0 < wedge (vel f p) (vel g p)
def RegularRim (f : Coeff) (K : Set Plane) := ∀ p ∈ rim K, vel f p ≠ 0

theorem RegularRim.of_orbit (hg : (field f).PeriodicOrbit K) : RegularRim f K := by
  obtain ⟨z,T,hz,hG⟩ := Lift.of_periodic hg
  intro p hp
  obtain ⟨t,rfl⟩ : p ∈ range (affine ∘ z) := by rw [lift_eq hG];exact hp.1
  exact hz.toTrajectory.affine_moving (hz.interior t).ne'

theorem Turns.equilibria (h : Turns f g) : zeros f=zeros g := by
  ext p;change vel f p=0 ↔ vel g p=0
  rcases h p with ⟨a,b⟩|hs
  · simp [a,b]
  constructor <;> intro he <;> simp [he,wedge] at hs

theorem Turns.enters (h : Turns f g) (he : RegularRim f K) : Enters g f K :=
  fun p hp => (h p).resolve_left fun hh => he _ hp hh.1

theorem RegularRim.strict (h : RegularRim f K) (hf : Guard f K)
    (hp : p ∈ closure (inner K)) (hn : p ≠ 0) : 0 < spin f p := by
  rcases hf.closure_cases hp with hr|hr
  · exact hf.positive hr hn
  exact (hf.moving hr).resolve_right (h p hr)

theorem Turns.pull (h : Turns f g) (hf : Guard f K) (he : RegularRim f K) : RadialPull g K := by
  intro p hp hn s hv
  have hr := he.strict hf hp hn
  have hw := (h p).resolve_left fun hh => spin_move hr hh.1
  rw [hv,wedge_scale₂,wedge_flip] at hw
  exact neg_of_mul_pos_left hw (neg_nonpos.mpr hr.le)

theorem Turns.orbit (h : Turns f g) (hf : Guard f K) (he : RegularRim f K)
    (hr : Rotor g) (ht : 0<tr g 0) (hd : 0<det g 0) (hz : (zeros g).Finite) :
    ∃ G, (field g).PeriodicOrbit G ∧ G ⊆ inner K ∧ FourCycles.Surrounds G 0 :=
  hf.pull_orbit hr (h.enters he) (h.pull hf he) ht hd hz

def mix (f g : Coeff) (t : ℝ) := f+t • g
theorem mix_zero (f g : Coeff) : mix f g 0=f := by simp [mix]
theorem mix_cont (f g : Coeff) : Continuous (mix f g) := by unfold mix;fun_prop
theorem mix_vel (f g : Coeff) (t : ℝ) (p : Plane) :
    vel (mix f g t) p=vel f p+t • vel g p := by ext <;> simp [mix,vel,hom] <;> ring

theorem Rotor.mixed (hf : Rotor f) (hg : Rotor g) (ht : 0≤t) : Rotor (mix f g t) := by
  refine ⟨by simp [mix_vel,hf.base,hg.base],?_⟩
  intro p hp
  rw [show initial (mix f g t) p=initial f p+t*initial g p by simp [initial,wedge,act,jac,mix];ring]
  exact add_pos_of_pos_of_nonneg (hf.rot _ hp) (mul_nonneg ht (hg.rot _ hp).le)

theorem Turns.mid (h : Turns f g) (ht : 0<t) : Turns f (mix f g t) := by
  intro p;rw [mix_vel]
  rcases h p with ⟨ha,hb⟩|hs
  · exact .inl ⟨ha,by simp [ha,hb]⟩
  right;rw [show wedge (vel f p) (vel f p+t • vel g p)=t*wedge (vel f p) (vel g p) by simp [wedge];ring]
  exact mul_pos ht hs

theorem Turns.last (h : Turns f g) (t : ℝ) : Turns (mix f g t) g := by
  intro p;rw [mix_vel]
  rcases h p with ⟨ha,hb⟩|hs
  · exact .inl ⟨by simp [ha,hb],hb⟩
  right;rw [show wedge (vel f p+t • vel g p) (vel g p)=wedge (vel f p) (vel g p) by simp [wedge];ring]
  exact hs

theorem biased_wedge (f g : Coeff) (d : ℝ) (p : Plane) :
    wedge (vel (bias f d) p) (vel g p) = wedge (vel f p) (vel g p)+d*spin g p := by
  simp [bias_vel,spin,wedge];ring

theorem Turns.exits (h : Turns f g) (hg : Guard g K) (hd : 0<d) : Exits (bias f d) g K := by
  intro p hp
  rcases h p with ⟨ha,hb⟩|hs
  · exact .inr ⟨hb,d,hd,by rw [bias_vel,ha,zero_add]⟩
  left;rw [biased_wedge]
  exact add_pos_of_pos_of_nonneg hs (mul_nonneg hd.le (hg.nonneg hp))

theorem Turns.push (h : Turns f g) (hg : Guard g K) (hd : 0<d) : RadialPush (bias f d) K := by
  intro p hp hn s hv
  rcases h p with ⟨ha,_⟩|hs
  · rw [bias_vel,ha,zero_add] at hv
    have he : d=s := smul_left_injective ℝ hn hv
    exact he ▸ hd
  have hw : 0 < wedge (vel (bias f d) p) (vel g p) := by
    rw [biased_wedge];exact add_pos_of_pos_of_nonneg hs (mul_nonneg hd.le (hg.closed_spin hp))
  rw [hv,wedge_scale₁] at hw
  exact pos_of_mul_pos_left hw (hg.closed_spin hp)

end Chambers.Wheel
