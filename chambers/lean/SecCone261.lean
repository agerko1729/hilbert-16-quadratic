import SecRotor261

/-! The velocities of two secant systems differ by a
linear function of y(x,y). Its size relative to the velocity
is uniformly controlled, even near the two fixed zeros. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecPair.Base
open Chambers.Affine Wheel
variable (P : Base)

def shift (Q : Base) (p : Plane) : Plane :=
  ((P.a-Q.a)*p.1+(Q.h-Q.d-P.h+P.d)*p.2,
    (Q.d-P.d)*p.1+(P.v-Q.v)*p.2)

theorem shift_zero (p : Plane) : P.shift P p=0 := by ext <;> simp [shift]
theorem shift_eq (Q : Base) (p : Plane) :
    vel Q.W p=vel P.W p+P.shift Q (p.2 • p) := by
  ext <;> simp [shift,vel,hom,W,SecWeak.S] <;> ring

abbrev Pair := Plane × Plane
abbrev Data := (Base × ℝ) × (Base × ℝ)

def equal (p : Pair) := p.1.1*p.2.1+p.1.2*p.2.2+SecWeak.D P.a P.v (-P.h) p.2
def testCone (q : Data) (p : Pair) :=
  wedge (act (q.1.1.B q.1.2) (p.1+P.shift q.1.1 p.2))
    (act (q.2.1.B q.2.2) (p.1+P.shift q.2.1 p.2))

theorem equal_base (p : Plane) : P.equal (vel P.W p,p.2 • p)=0 := by
  simp [equal,vel,W,hom,SecWeak.S,SecWeak.D];ring

theorem equal_scale (c : ℝ) (p : Pair) : P.equal (c • p)=c^2*P.equal p := by
  simp [equal,SecWeak.D];ring

theorem cone_scale (q : Data) (c : ℝ) (p : Pair) :
    P.testCone q (c • p)=c^2*P.testCone q p := by simp [testCone,shift,act,wedge];ring

theorem cone_eval (q : Data) (p : Plane) :
    P.testCone q (vel P.W p,p.2 • p)=wedge (vel (q.1.1.F q.1.2) p) (vel (q.2.1.F q.2.2) p) := by
  simp only [testCone,←shift_eq,F,SaddleForm.vel_left]

set_option maxHeartbeats 600000 in
theorem testCone_cont : Continuous (fun z : Data × Pair => P.testCone z.1 z.2) := by
  unfold testCone wedge act shift B a h d SecWeak.H SecWeak.A x u r v
  fun_prop

variable {P} {s t : ℝ}
theorem Valid.comparison (w : P.Valid) (ht : s<t) :
    ∀ᶠ q : Data in 𝓝 ((P,t),(P,s)), Turns (q.1.1.F q.1.2) (q.2.1.F q.2.2) := by
  let Q := ((P,t),(P,s))
  have hnear : ∀ᶠ q in 𝓝 Q, ∀ p∈Metric.sphere (0:Pair) 1,P.equal p=0 → 0<P.testCone q p := by
    apply (isCompact_sphere (0:Pair) 1).eventually_forall_of_forall_eventually
    intro p hp
    by_cases hn : P.equal p=0
    · have hm : p.1≠0 := by
        intro hv
        have hz : p.2≠0 := by
          intro h
          rw [show p=0 from Prod.ext hv h] at hp
          simp at hp
        have he := w.gap.pos hz
        simp [equal,hv] at hn
        exact he.ne' hn
      have hh : 0<P.testCone Q p := by
        simp only [Q,testCone,shift_zero,add_zero,turns]
        have h : SecWeak.Gap 1 P.u (-P.x) := ⟨one_pos,by simpa using w.1⟩
        exact mul_pos (sub_pos.mpr ht) (by simpa [SecWeak.D,R,sub_eq_add_neg] using h.pos hm)
      have hc := P.testCone_cont
      have hf : ∀ᶠ z in 𝓝 (Q,p), 0<P.testCone z.1 z.2 :=
        (hc.tendsto (Q,p)).eventually (eventually_gt_nhds hh)
      filter_upwards [hf] with z hz _;exact hz
    have hc : Continuous (fun z : Data × Pair => P.equal z.2) := by unfold equal SecWeak.D;fun_prop
    have hf : ∀ᶠ z in 𝓝 (Q,p), P.equal z.2≠0 :=
      (hc.tendsto (Q,p)).eventually (eventually_ne_nhds hn)
    filter_upwards [hf] with z hh he;exact (hh he).elim
  filter_upwards [hnear] with q hq p
  let y := (vel P.W p,p.2 • p)
  by_cases he : y=0
  · have h₀ : vel P.W p=0 := congrArg Prod.fst he
    have h₁ : p.2 • p=0 := congrArg Prod.snd he
    have hz (Q : Base) (s : ℝ) : vel (Q.F s) p=0 := by
      rw [F,SaddleForm.vel_left,P.shift_eq Q p,h₀,h₁]
      simp [shift,act]
    exact .inl ⟨hz ..,hz ..⟩
  right
  let c:=‖y‖⁻¹
  have hval : c • y∈Metric.sphere (0:Pair) 1 := by
    simp [norm_smul,c,norm_ne_zero_iff.mpr he]
  have hu := hq _ hval (by rw [equal_scale,show P.equal y=0 from P.equal_base p,mul_zero])
  rw [cone_scale,show P.testCone q y=_ from P.cone_eval q p] at hu
  exact pos_of_mul_pos_right hu (sq_nonneg c)

end Chambers.SecPair.Base
