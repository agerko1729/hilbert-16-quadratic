import SkiesDrift261

/-! Either extreme mark with the other trace fixed at zero
can be put into this centered chart. -/
open Set Filter Function
noncomputable section
namespace Chambers.Skies.Drift
open Chambers.Affine Wheel
variable (d : Drift)

def c := (d.w+d.q)*(d.w+d.s)/d.w
def W (p : ℝ) := p^2+d.k*(p-d.q)*(p-d.s)
def L (x : Plane) := x.1+d.q*d.s*x.2+d.c
def Q (x : Plane) := x.1*x.2+x.1/d.w+d.w*x.2
def f (p : ℝ) : Coeff :=
  ![0,d.k*d.c-d.W p/d.w,-(d.k*p*d.c+d.W p)*d.w,d.k,d.k*(d.q*d.s-p*d.w)-d.W p,-d.k*p*d.w*d.q*d.s,
    0,1/d.w,d.w,0,1,0]
def Y (x : Plane) := x.2+1/d.w
def Z (x : Plane) := 1/d.Y x
def U (x : Plane) := x.1+d.w-d.Z x
def V (p : ℝ) (x : Plane) := d.U x/H (d.Z x) p
def pos (p X v : ℝ) : Plane := (v*H X p+X-d.w,1/X-1/d.w)
def map (p P : ℝ) (x : Plane) := d.pos P (d.Z x) (d.V p x)
def edge : Set Plane := {x | 0<d.Y x}
def strip : Set Plane := {x | 0<d.Y x ∧ 0<1+d.q*d.Y x ∧ 0<1+d.s*d.Y x}

variable (p : ℝ) (x : Plane)

theorem eval : vel (d.f p) x=(d.k*(x.1-p*d.w*x.2)*d.L x-d.W p*d.Q x,d.Q x) := by
  ext <;> simp [vel,hom,f,Q,L] <;> ring

theorem base : vel (d.f p) 0=0 := by rw [eval];simp [Q]
theorem trace : tr (d.f p) 0=d.k*d.c-d.W p/d.w+d.w := by simp [tr,f]

theorem Y_pos (X v : ℝ) : d.Y (d.pos p X v)=1/X := by simp [Y,pos]
theorem Z_pos (X v : ℝ) : d.Z (d.pos p X v)=X := by simp [Z,Y_pos]
theorem U_pos (X v : ℝ) : d.U (d.pos p X v)=v*H X p := by rw [U,Z_pos];simp [pos]
theorem Y_map (P : ℝ) : d.Y (d.map p P x)=d.Y x := by simp [map,Y_pos,Z]
theorem zero_map (P : ℝ) : d.map p P 0=0 := by simp [map,pos,V,U,Z,Y]

namespace Good
variable {d p x} (h : d.Good p) {P X v : ℝ}
include h

theorem cp : 0<d.c := div_pos (mul_pos h.hq h.hs) h.hw
theorem kp : 0<d.k := zero_lt_one.trans h.hk
theorem jac_pos : 0<(jac (d.f p) 0).1.2 := by simp [jac,f,h.hw]
theorem index : det (d.f p) 0=d.k*d.c*(d.w+p) := by simp [det,f];field_simp [h.hw.ne'];ring
theorem positive : 0<det (d.f p) 0 := by rw [h.index];exact mul_pos (mul_pos h.kp h.cp) (add_pos h.hw h.hp)
theorem rotor (hf : Node.Focus (jac (d.f p) 0)) : Rotor (d.f p) :=
  ⟨d.base p,fun _ hx=>pos_of_mul_pos_right (hf.sign hx) h.jac_pos.le⟩

theorem preserved (hf : Node.Focus (jac (d.f p) 0)) (hp : p≤P) (ht : 0≤tr (d.f P) 0) :
    Node.Focus (jac (d.f P) 0) := by
  rw [Node.Focus,trace_jac,determinant_jac] at hf ⊢
  have he : d.W p ≤ d.W P := add_le_add (pow_le_pow_left₀ h.hp.le hp 2)
    (mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_sub_right hp _) h.kp.le)
      (sub_le_sub_right hp _) (sub_pos.mpr h.h₂).le (mul_nonneg h.kp.le (sub_nonneg.mpr (h.h₁.le.trans hp))))
  have ha : tr (d.f P) 0≤tr (d.f p) 0 := by
    rw [trace,trace];linarith only [div_le_div_of_nonneg_right he h.hw.le]
  have hd : det (d.f p) 0≤det (d.f P) 0 := by
    rw [h.index,(h.up hp).index];exact mul_le_mul_of_nonneg_left (add_le_add_right hp _) (mul_pos h.kp h.cp).le
  linarith only [hf,hd,pow_le_pow_left₀ ht ha 2]

theorem V_pos (hx : 0<X) : d.V p (d.pos p X v)=v := by
  rw [V,Z_pos,U_pos,mul_div_cancel_right₀ _ (H_pos (add_pos hx h.hp)).ne']

theorem restore (hy : 0<d.Y x) : d.pos p (d.Z x) (d.V p x)=x := by
  have hv : 0<d.Z x := one_div_pos.mpr hy
  unfold pos V
  rw [div_mul_cancel₀ _ (H_pos (add_pos hv h.hp)).ne']
  ext <;> simp [U,Z,Y]

theorem inverse (hg : d.Good P) (hy : 0<d.Y x) : d.map P p (d.map p P x)=x := by
  unfold map
  rw [Z_pos,hg.V_pos (X:=d.Z x) (one_div_pos.mpr hy)]
  exact h.restore hy

theorem starts : (0:Plane)∈d.strip := by
  have hi (q : ℝ) (hq : 0<d.w+q) : 0<1+q*d.Y 0 := by
    rw [show 1+q*d.Y 0=(d.w+q)/d.w by simp [Y];field_simp [h.hw.ne']]
    exact div_pos hq h.hw
  exact ⟨by simp [Y,h.hw],hi _ h.hq,hi _ h.hs⟩

theorem stop (hx : x∈d.strip) (hn : x≠0) (hs : spin (d.f p) x≤0) : x.2≠0 ∧ (vel (d.f p) x).2≠0 := by
  have hv := d.eval p x
  rw [spin,hv] at hs
  change x.1*d.Q x-x.2*(d.k*(x.1-p*d.w*x.2)*d.L x-d.W p*d.Q x)≤0 at hs
  have hy : x.2≠0 := by
    intro he
    have hu : x.1≠0 := fun hh => hn (Prod.ext hh he)
    simp [he,Q] at hs
    rw [←mul_div_assoc,←pow_two] at hs
    exact (div_pos (sq_pos_of_ne_zero hu) h.hw).not_ge hs
  refine ⟨hy,?_⟩
  rw [hv]
  intro hz
  change d.Q x=0 at hz
  have hh : x.1*d.Y x= -d.w*x.2 := by unfold Y Q at *;linear_combination hz
  have hl : d.L x*d.Y x=(1+d.q*d.Y x)*(1+d.s*d.Y x) := by
    unfold L Y c at *
    field_simp [h.hw.ne'] at hh ⊢
    linear_combination d.w*hh
  have ht : 0<d.L x := pos_of_mul_pos_left (hl.symm ▸ mul_pos hx.2.1 hx.2.2) hx.1.le
  have hu : 0 < -x.2*(x.1-p*d.w*x.2) := by
    apply pos_of_mul_pos_left _ hx.1.le
    have he : -x.2*(x.1-p*d.w*x.2)*d.Y x=d.w*x.2^2*(1+p*d.Y x) := by linear_combination -x.2*hh
    rw [he];exact mul_pos (mul_pos h.hw (sq_pos_of_ne_zero hy)) (add_pos zero_lt_one (mul_pos h.hp hx.1))
  rw [hz] at hs
  linarith only [hs,mul_pos (mul_pos hu h.kp) ht]

end Good
end Chambers.Skies.Drift