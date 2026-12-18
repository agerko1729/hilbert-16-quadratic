import SctCutWedge261
import SctDeform261
import Mathlib.Topology.UrysohnsLemma

/-! Proper perturbations of the identity and
    the exact difference of transported velocities. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Cut
open Wheel
abbrev Pulse := (Base×ℝ)×ℝ
def fresh (P : Base) (q : Pulse) := P+q.1.2 • q.1.1
def fnew (P : Base) (q : Pulse) := bias (fresh P q).W (q.1.2*q.2)
def changeAt (E : Base) (x : Plane) := vel E.W x-vel (0:Base).W x
def stage (E : Base) : Pulse := ((E,0),0)
def liftMap (V : Plane→Plane) (s : ℝ) (x : Plane) := x+s • V x
def reaction (P : Base) (V : Plane→Plane) (q : Pulse) (x : Plane) :=
  changeAt q.1.1 x+q.2 • x-Lyap.homD P.W (x,1) (V x,0)-q.1.2 • hom P.W (V x) 0+
    fderiv ℝ V x (vel (fnew P q) x)

theorem fresh_eq (P : Base) (q : Pulse) (p : Plane) :
    vel (fresh P q).W p=vel P.W p+q.1.2 • changeAt q.1.1 p := by
  ext <;> simp [changeAt,fresh,Base.W,Base.a,Base.b,Base.h,Base.d,vel,hom,SecWeak.S] <;> ring

theorem fnew_eq (P : Base) (q : Pulse) (p : Plane) :
    vel (fnew P q) p=vel P.W p+q.1.2 • (changeAt q.1.1 p+q.2 • p) := by
  rw [fnew,bias_vel,fresh_eq,smul_add,smul_smul,add_assoc]

theorem move_vel (P : Base) (s : ℝ) (x p : Plane) :
    vel P.W (x+s • p)=vel P.W x+s • Lyap.homD P.W (x,1) (p,0)+s^2 • hom P.W p 0 := by
  ext <;> simp [vel,hom,Lyap.homD] <;> ring

variable {P E : Base} {q : Pulse} {x : Plane} {V : Plane→Plane}

theorem move_rate (hv : DifferentiableAt ℝ V x) :
    let L:=liftMap V q.1.2
    DifferentiableAt ℝ L x ∧ fderiv ℝ L x (vel (fnew P q) x)=vel P.W (L x)+q.1.2 • reaction P V q x := by
  have hd:=(hasFDerivAt_id (𝕜:=ℝ) x).add (hv.hasFDerivAt.const_smul q.1.2)
  change HasFDerivAt (liftMap V q.1.2) _ x at hd
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.fderiv,liftMap,move_vel]
  simp only [reaction,add_apply,ContinuousLinearMap.id_apply,smul_apply]
  nth_rewrite 1 [fnew_eq]
  module

theorem stage_reaction (P E : Base) (V : Plane→Plane) (x : Plane) :
    reaction P V (stage E) x=changeAt E x-Lyap.homD P.W (x,1) (V x,0)+fderiv ℝ V x (vel P.W x) := by
  unfold reaction;rw [fnew_eq];simp [stage]

theorem peg_reaction (P E : Base) (V : Plane→Plane) :
    reaction P V (stage E) (1,0)=corner P (V (1,0)) := by
  rw [stage_reaction,show vel P.W (1,0)=0 from (SecWeak.other ..).1,map_zero,add_zero]
  ext <;> simp [changeAt,vel,hom,Lyap.homD,Base.W,SecWeak.S,corner] <;> ring

structure Cover (V : Plane→Plane) (S : Set Plane) : Prop where
  bare : V 0=0
  cont : Continuous V
  compact : IsCompact S
  outside : ∀ p,p∉S → V p=0

variable {S : Set Plane}
def Cover.step (h : Cover V S) (s : ℝ) : Wheel.Deform where
  R:=liftMap V s
  zero:=by simp [liftMap,h.bare]
  contR:=by have:=h.cont;unfold liftMap;fun_prop
  proper H hH:=by
    have hc : Continuous (liftMap V s) := by have:=h.cont;unfold liftMap;fun_prop
    apply (hH.union h.compact).of_isClosed_subset (hH.isClosed.preimage hc)
    intro p hp
    rcases em (p∈S) with he|he
    · right;exact he
    left
    change liftMap V s p∈H at hp
    simpa [liftMap,h.outside _ he] using hp

theorem Cover.reach (h : Cover V S) {T : Set Plane} {s : ℝ} {p : Plane} (hp : liftMap V s p∈T) : p∈T∪S := by
  rcases em (p∈S) with he|he
  · right;exact he
  left;simpa [liftMap,h.outside _ he] using hp

theorem Cover.localize {H : Set Plane} (hk : IsCompact H) (hn : 0∉H)
    (hc : ∀ x∈H, ContDiffAt ℝ 1 V x) :
    ∃ W S,Cover W S ∧ ∀ p∈H,W =ᶠ[𝓝 p] V := by
  let U:={x:Plane|x≠0 ∧ ContDiffAt ℝ 1 V x}
  have hu : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hx,hd⟩
    exact (eventually_ne_nhds hx).and (hd.eventually (by simp))
  have hs : H⊆U:=fun x hx=>⟨fun he=>hn (he ▸ hx),hc _ hx⟩
  obtain ⟨u,h₁,h₂,h₃,_⟩:=exists_continuousMap_one_of_isCompact_subset_isOpen hk hu hs
  let W:=fun x=>min 1 (2*u x) • V x
  have hzero (p : Plane) (hp : p∉tsupport u) : W p=0 := by
    have he : u p=0 := not_not.mp fun hn=>hp (subset_closure hn)
    simp [W,he]
  refine ⟨W,tsupport u,⟨hzero _ (fun he=>(h₃ he).1 rfl),?_,h₂,hzero⟩,?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro x
    by_cases he : x∈tsupport u
    · have hv := (h₃ he).2.continuousAt
      unfold W;fun_prop
    apply continuousAt_const.congr_of_eventuallyEq
    filter_upwards [h₂.isClosed.isOpen_compl.eventually_mem he] with p hp
    exact hzero p hp
  intro x hx
  have he : (1/2:ℝ)<u x := by rw [h₁ hx];norm_num
  filter_upwards [u.continuous.continuousAt.eventually_const_lt he] with p hp
  unfold W;rw [min_eq_left (by linarith only [hp]),one_smul]

end Chambers.Sct.Cut