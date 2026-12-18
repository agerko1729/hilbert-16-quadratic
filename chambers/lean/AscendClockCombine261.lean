import AscendClockBundle261
import AscendClockCols261

/-! The moment ratio equals the shear response up to
the moving-section term. That term and its first radial
derivative vanish at a cubic contact. -/
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Joint.Bundle
open FourCycles
open Variation (point Input OnSection Germ Branch)
open Restoration (slice)
open Motion (col Q)
variable {p : Params} {a : Base → Plane} {x : ℝ} (b : Bundle p a x)
variable {u : Input} {β : ℝ → ℝ}

def unit (i : ℝ) : Point := if i=0 then bias else shear
def scale (u : Input) := b.s.maps.finalWeight p u*b.m.normal p (chart p u)
def force (v : Point) (u : Input) := col (gapD p a) v (chart p u)-
  (b.s.maps.finalWeight p u-1)* (b.m.startForce p v (chart p u)/b.scale u)

theorem signal (r : Regular b.m p (gapD p a) (chart p u))
    (hz : gapD p a (chart p u)=0) (hs : b.scale u≠0) {i : ℝ} (hi : i=0 ∨ i=1)
    (hv : ChamberClock.signal b.s.maps p i u≠0) :
    ChamberClock.signal b.s.maps p i u*b.force (unit i) u=
      (∫ t in 0..b.s.maps.time u, b.s.maps.weight p u t*(b.s.maps.run u t).2*(1+(b.s.maps.run u t).2)) / b.scale u := by
  have hc : Continuous (fun z : Plane => z.2^i) := by rcases hi with rfl|rfl <;> simp <;> fun_prop
  have hu (z : Plane) : Regular.vector p (unit i) z=(z.2^i,0) := by
    rcases hi with rfl|rfl <;> simp [Regular.vector,unit,shear,bias]
  have hh := r.press hz (unit i) _ hc hu
  simp only [b.matchAt.weight,b.matchAt.time,b.matchAt.run,chart_fit] at hh
  have hk : b.scale u*b.force (unit i) u=
      ∫ t in 0..b.s.maps.time u, b.s.maps.weight p u t*(b.s.maps.run u t).2^i*
        ((p.vary u.2).field.eval (b.s.maps.run u t)).2 := by
    rw [hh]
    change _=b.scale u*col _ _ _ - (b.s.maps.finalWeight p u-1)*_
    unfold force
    field_simp
  unfold ChamberClock.signal at hv ⊢
  rw [←hk] at hv ⊢
  have hn := right_ne_zero_of_mul (div_ne_zero_iff.mp hv).2
  field_simp

def paths (p : Params) (β : ℝ → ℝ) (t : ℝ) := chart p (point t (β t))
def phase (b : Bundle p a x) (β : ℝ → ℝ) (i t : ℝ) :=
  ChamberClock.signal b.s.maps p i (point t (β t))

variable (w : Branch (gapD p a ∘ chart p) x β)
    (hd : deriv (slice (gapD p a ∘ chart p) 0) x=0)
    (h₂ : iteratedDeriv 2 (slice (gapD p a ∘ chart p) 0) x=0)

include w in
theorem path_zero : paths p β x=loc p x := by rw [paths,w.start,chart_point]

include w in
theorem path_D : HasDerivAt (paths p β) rad x := by
  have he : paths p β=(fun t => loc p t+(β t) • bias) := by
    funext t
    ext <;> simp [paths,chart,loc,point,Params.vary,base,bias]
  rw [he]
  have hh : HasDerivAt (loc p) rad x := (hasDerivAt_id x).prodMk (hasDerivAt_const x (base p))
  simpa using hh.fun_add (w.deriv.smul_const bias)

include w hd in
theorem phase_zero (i : ℝ) : b.phase β i x=ChamberClock.moment i b.s.path := by
  rw [phase,w.start];exact ChamberClock.signal_eq b.s.regular b.s.root

include hd in
theorem weight_one : b.s.maps.finalWeight p (point x 0)=1 :=
  b.s.regular.final_neutral b.s.root hd

include hd in
theorem scale_pos : 0<b.scale (point x 0) := by
  rw [scale,b.weight_one hd,chart_point,one_mul]
  exact b.r.orientation

include w hd h₂ in
theorem scale_reg : DifferentiableAt ℝ (fun y => b.scale (point y (β y))) x := by
  have hr : Variation.Regular b.s.maps p (gapD p a ∘ chart p) (x,0) := b.s.regular
  have ht := hr.final_rate w hd h₂
  exact ht.differentiableAt.fun_mul
    (b.r.normal_reg.hasFDerivAt.comp_hasDerivAt_of_eq x (path_D w) (path_zero w).symm).differentiableAt

include hd in
theorem force_eq (v : Point) : b.force v (point x 0)=col (gapD p a) v (loc p x) := by
  rw [force,chart_point,b.weight_one hd,sub_self,zero_mul,sub_zero]

include w hd h₂ in
theorem force_D (hD : AnalyticAt ℝ (gapD p a) (loc p x)) (v : Point) :
    HasDerivAt (fun y => b.force v (point y (β y))) (Q (gapD p a) (loc p x) rad v) x := by
  have hr : Variation.Regular b.s.maps p (gapD p a ∘ chart p) (x,0) := b.s.regular
  have ht := hr.final_rate w hd h₂
  have he := (b.r.force_reg v).hasFDerivAt.comp_hasDerivAt_of_eq x (path_D w) (path_zero w).symm
  have hs := b.scale_reg w hd h₂
  have ho : b.scale (point x (β x))≠0 := by rw [w.start];exact (b.scale_pos hd).ne'
  have hh := (Motion.col_D (a:=v) hD (path_D w) (path_zero w)).fun_sub
    ((ht.sub_const 1).fun_mul (he.fun_div hs.hasDerivAt ho))
  simp only [w.start,b.weight_one hd,sub_self,zero_mul,add_zero,sub_zero] at hh
  exact hh

end Chambers.Ascend.Joint.Bundle