import SpokeTest261
import SecStrike261
import ShiftStep261

/-! Shearing a periodic guard leaves its intersections with the
    horizontal axis in place and makes both secant tangencies strict. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Spoke
open Chambers.Affine Wheel
variable {f g : Coeff} {K : Set Plane} {x s t : ℝ}
def matrix (s : ℝ) : Matrix2 := ((1,0),(s,1))
def slip (s : ℝ) (p : Plane) : Plane := (p.1+s*p.2,p.2)
def swung (s : ℝ) (g : Coeff) := change (matrix s) 0 g
@[simp] theorem flat (s : ℝ) : determinant (matrix s)=1 := by simp [determinant,matrix,wedge]
@[simp] theorem forward (s : ℝ) (p : Plane) : act (matrix s) p=slip s p := by simp [act,matrix,slip]
theorem push (s : ℝ) (g : Coeff) : Pushes (matrix s) 0 g (swung s g) := change_spec _ _ _ (by simp)
theorem continuous_swing (g : Coeff) : Continuous (fun s => swung s g) :=
  continuous_iff_continuousAt.mpr (fun _ => change_contAt (by unfold matrix;fun_prop)
    continuousAt_const continuousAt_const (by simp))
@[simp] theorem swing_zero (g : Coeff) : swung 0 g=g := change_id g
@[simp] theorem slip_zero (p : Plane) : slip 0 p=p := by simp [slip]
@[simp] theorem slip_peg (s x : ℝ) : slip s (peg x)=peg x := by simp [slip,peg]
@[simp] theorem unslip (s : ℝ) (p : Plane) : slip (-s) (slip s p)=p := by ext <;> simp [slip]
theorem motion (s : ℝ) (f : Coeff) (p : Plane) :
    vel (swung s f) (slip s p)=slip s (vel f p) := by
  simpa only [forward,add_zero] using (push s f).forward p

def diff (f : Coeff) (s : ℝ) (p : Plane) : Plane :=
  (p.2*(f 1+f 3*(2*p.1+s*p.2)+f 4*p.2),p.2*(f 7+f 9*(2*p.1+s*p.2)+f 10*p.2))
def changeD (f g : Coeff) (s : ℝ) (p : Plane) :=
  (vel f (slip s p)).2*(vel g p).2-wedge (diff f s p) (vel g p)
theorem change_vel (s : ℝ) (f : Coeff) (p : Plane) :
    vel f (slip s p) = vel f p + s • diff f s p := by
  ext <;> simp [vel,hom,slip,diff] <;> ring
theorem rule (r : Rail g) (he : Rail.Shift g f t) (s : ℝ) (p : Plane) :
    wedge (vel f (slip (-t*s) p)) (vel (swung (-t*s) g) (slip (-t*s) p)) =
      t*(r.c*p.2^2*r.L p + s*changeD f g (-t*s) p) := by
  rw [motion,changeD,change_vel]
  have hh := r.forward (p:=p) he
  simp only [wedge,slip,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hh ⊢
  linear_combination hh

theorem raise (r : Rail g) (he : Rail.Shift g f t) (h : Guard g K) (hr : RegularRim g K) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),∀p∈rim K,0<r.c*p.2^2*r.L p+s*changeD f g (-t*s) p := by
  let P := fun p : Plane => r.c*p.2^2*r.L p
  let R := fun z : ℝ × Plane => changeD f g (-t*z.1) z.2
  have hp : Continuous P := by unfold P Rail.L Rail.S;fun_prop
  have hd : Continuous R := by unfold R changeD diff vel hom slip wedge;fun_prop
  have hv : ∀ᶠ s in 𝓝 (0:ℝ),∀p∈rim K,0<s → 0<P p+s*R (s,p) := by
    apply h.compact_rim.eventually_forall_of_forall_eventually
    intro p hu
    have hl := r.moving_pos h (fun q hq hh => (hr q hq hh).elim) (Guard.rim_closure hu) (hr p hu)
    by_cases hy : p.2=0
    · have hz : (vel g p).2≠0 := by
        intro hz
        exact hr p hu (Prod.ext (by simp [r.field,hy]) hz)
      have hj : 0<R (0,p) := by
        simp only [R,changeD,mul_zero,slip_zero,diff,hy,zero_mul,wedge,sub_self,sub_zero]
        rw [he p]
        simpa [hy] using mul_self_pos.mpr hz
      have hx : Continuous (fun z : ℝ × Plane => r.L z.2) := r.contL.comp continuous_snd
      filter_upwards [hd.continuousAt.eventually_const_lt hj,hx.continuousAt.eventually_const_lt hl] with z hh hz hs
      exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg r.scale.le (sq_nonneg _)) hz.le) (mul_pos hs hh)
    have hc : Continuous (fun z : ℝ × Plane => P z.2+z.1*R z) := by fun_prop
    have hh : 0<P p+0*R (0,p) := by
      rw [zero_mul,add_zero]
      exact mul_pos (mul_pos r.scale (sq_pos_of_ne_zero hy)) hl
    exact ((hc.continuousAt (x:=(0,p))).eventually_const_lt hh).mono fun _ hz _ => hz
  filter_upwards [hv.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs ht p hp
  exact hs _ hp ht
end Chambers.Spoke