import SingleLimit261
import WallTest261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.AlignMark
open Chambers.Affine Wheel
variable {f g : Coeff} {p n u : Plane} {M : Matrix2}

def turn (f : Coeff) (p v : Plane) := wedge v (act (jac f p) v)
def Forward (f : Coeff) (p : Plane) := ∀v:Plane,v≠0 → ang f v=0 → 0<turn f p v
theorem forward_moment (h : Pushes M u f g) (p v : Plane) :
    turn g (act M p+u) (act M v)=determinant M*turn f p v := by
  rw [turn,turn,←act_comp,h.derivative,act_comp,act_wedge]
theorem Forward.push (h : Forward f p) (hv : Pushes M u f g) (he : 0<determinant M) :
    Forward g (act M p+u) := by
  intro v hn ha
  let x := act (inv M) v
  have hx : act M x=v := act_inv _ _ hv.nonsingular
  have hu : x≠0 := by intro e;rw [e,act_zero] at hx;exact hn hx.symm
  rw [←hx,hv.angular] at ha
  rw [←hx,forward_moment hv]
  exact mul_pos he (h _ hu ((mul_eq_zero.mp ha).resolve_left he.ne'))
theorem Forward.near (h : Forward f p) : ∀ᶠ w : Coeff × Plane in 𝓝 (f,p),Forward w.1 w.2 := by
  have hp : ∀ᶠ w : Coeff × Plane in 𝓝 (f,p),∀v∈Metric.sphere (0:Plane) 1,
      ang w.1 v=0 → 0<turn w.1 w.2 v := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro v hv
    have he : v≠0 := by intro e;simp [e] at hv
    by_cases ha : ang f v=0
    · have hc : Continuous (fun w:(Coeff × Plane) × Plane => turn w.1.1 w.1.2 w.2) := by
        unfold turn wedge act jac;fun_prop
      exact ((hc.tendsto ((f,p),v)).eventually_const_lt (h _ he ha)).mono fun _ ht _ => ht
    have hc : Continuous (fun w:(Coeff × Plane) × Plane => ang w.1.1 w.2) := by
      unfold ang hom;fun_prop
    exact ((hc.tendsto ((f,p),v)).eventually_ne ha).mono fun _ ht hu => (ht hu).elim
  filter_upwards [hp] with w hw v hn ha
  let c := ‖v‖⁻¹
  have hh := hw (c • v) (by simp [norm_smul,c,hn])
    (by rw [Sector.scale_a,ha,mul_zero])
  have he : turn w.1 w.2 (c • v)=c^2*turn w.1 w.2 v := by simp [turn,wedge,act];ring
  rw [he] at hh
  exact pos_of_mul_pos_right hh (sq_nonneg _)

theorem Forward.upper {r : Offset.Raw} (h : Forward r.make p) : 0<p.2 := by
  have hp := h (1,0) (by simp) (by simp [ang,hom,Offset.Raw.make])
  simpa [turn,jac,wedge,act,Offset.Raw.make] using hp

end Chambers.AlignMark