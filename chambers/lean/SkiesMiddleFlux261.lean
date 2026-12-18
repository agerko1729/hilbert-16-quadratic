import SkiesMiddleType261

/-! A primitive for the secant multiplier test.
Subtracting an exact differential of the ordinate leaves
a defect which is a multiple of the squared vertical velocity. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Mast
open Chambers.Affine Chart Wheel Trine
variable {w : Data} (r : Mast w) (h : w.Roots) {x : Plane} {z : ℝ→Plane} {t : ℝ}

def grad (y : ℝ) := w.k*(w.C+r.b-w.C*r.b*y-1/y)
def pre (y : ℝ) := (Real.log (1-w.B*y)/w.B-Real.log (1-r.a*y)/r.a)/(w.B-r.a)
def weight (x : Plane) := Real.log (r.leg x)-w.k*Real.log x.2-r.δ*r.pre x.2
def gapAt (x : Plane) := (1-w.B*x.2)*(1-r.a*x.2)
def waste (x : Plane) := (Data.arcQ (x,1))^2/(-r.leg x*r.gapAt x)
def flux (x : Plane) := r.grad x.2-r.δ*r.waste x
def Domain (x : Plane) := 1/w.B<x.2 ∧ 0<r.σ*r.leg x

include h
theorem leg_base (hp : 1/w.B<x.2) : r.σ*r.gapAt x<0 := by
  have hy := (one_div_pos.mpr h.posB).trans hp
  have hd := (div_lt_iff₀ h.posB).mp hp
  have he := r.gap h (q:=(x,1)) hy zero_le_one ((div_lt_iff₀ hy).mpr (by linarith only [hd]))
  unfold gapAt
  linarith only [mul_neg_of_pos_of_neg (show 0<r.σ*(1-r.a*x.2) from he) (show 1-w.B*x.2<0 by linarith only [hd])]

theorem terms (hx : r.Domain x) :
    0<x.2 ∧ r.leg x≠0 ∧ r.gapAt x≠0 ∧ 0≤r.waste x := by
  have hh := r.leg_base h hx.1
  have hi : 0< -r.leg x*r.gapAt x := by
    apply pos_of_mul_pos_right _ (sq_nonneg r.σ)
    linarith only [mul_neg_of_pos_of_neg hx.2 hh]
  exact ⟨(one_div_pos.mpr h.posB).trans hx.1,right_ne_zero_of_mul hx.2.ne',right_ne_zero_of_mul hh.ne,
    div_nonneg (sq_nonneg _) hi.le⟩

theorem dpre {f : ℝ→ℝ} {v : ℝ} (hv : HasDerivAt f v t) (hy : (1-w.B*f t)*(1-r.a*f t)≠0) :
    HasDerivAt (r.pre ∘ f) (-v*f t/((1-w.B*f t)*(1-r.a*f t))) t := by
  have ha : r.a≠0 ∧ w.B-r.a≠0 := by
    rcases r.shape with ⟨he,_⟩|⟨he,_⟩
    · rw [he,sub_neg_eq_add];exact ⟨neg_ne_zero.mpr h.v.ne',(add_pos h.posB h.v).ne'⟩
    rw [he];exact ⟨h.posA.ne',sub_ne_zero.mpr h.hA.ne⟩
  have h₁ := (((hv.const_mul w.B).const_sub 1).log (left_ne_zero_of_mul hy)).div_const w.B
  have h₂ := (((hv.const_mul r.a).const_sub 1).log (right_ne_zero_of_mul hy)).div_const r.a
  apply ((h₁.sub h₂).div_const (w.B-r.a)).congr_deriv
  have hi : 1-f t*r.a≠0 := by rw [mul_comm];exact right_ne_zero_of_mul hy
  field_simp [hi,ha.1,ha.2,h.posB.ne',left_ne_zero_of_mul hy,right_ne_zero_of_mul hy];ring

theorem dweight (hz : HasDerivAt z (vel w.f (z t)) t) (hx : r.Domain (z t)) :
    HasDerivAt (r.weight ∘ z) (r.flux (z t)) t := by
  obtain ⟨hy,hl,hg,_⟩ := r.terms h hx
  have hd : HasDerivAt (fun s=>(z s).2) (Data.arcQ (z t,1)) t := by
    have he : HasDerivAt (fun s=>(z s).2) (vel w.f (z t)).2 t := hz.snd
    rw [vel,r.velo h (z t,1)] at he;exact he
  have hl' := (r.dLeg h (i:=1) (by simpa using hz)).log hl
  have ha := (hl'.sub ((hd.log hy.ne').const_mul w.k)).sub ((r.dpre h hd hg).const_mul r.δ)
  apply ha.congr_deriv
  unfold flux waste grad
  change (1*(_+_)/r.leg (z t)-w.k*(_/(z t).2)-r.δ*(-_*(z t).2/r.gapAt (z t)))=_
  field_simp [hy.ne',hl,hg]
  unfold gapAt branch leg alt arc edge Data.arcQ;dsimp;ring

theorem cflux (hx : r.Domain x) : ContinuousAt r.flux x := by
  obtain ⟨hy,hl,hg,_⟩ := r.terms h hx
  have he := mul_ne_zero (neg_ne_zero.mpr hl) hg
  have ht := hy.ne'
  unfold flux waste grad gapAt leg arc edge Data.arcQ;fun_prop (disch := assumption)
end Chambers.Skies.Median.Mast