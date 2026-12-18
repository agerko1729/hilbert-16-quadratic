import AscendBasinForward261

/-! A positive velocity shear preserves every affine zero.
Renormalizing it decreases the damping ordinate and preserves
an explicit ratio of angular coefficients. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Shear
open Chambers.Affine
open FourCycles (Params)
open Bautin (model)
variable {p : Params} {s : ℝ} {m : Plane}

def A (p : Params) (s : ℝ) := 1+s*(p.A-1)
def N (p : Params) (s : ℝ) := A p s/(s*p.A)
def ε (p : Params) (s : ℝ) := N p s/s-1
def amend (p : Params) (s : ℝ) : Coeff :=
  ![s*(p.j+ε p s*p.A*p.t),s*(1-p.A),s*p.e,s*p.q,s*(1+ε p s),s*p.C,
    s*p.A*p.t,0,0,0,s,0]
def push (p : Params) (s : ℝ) : Params :=
  ⟨p.q,(s/N p s)^2*p.C,A p s,s^2/N p s*p.e,s^2*(p.j+ε p s*p.A*p.t)⟩
def mat (p : Params) (s : ℝ) : Matrix2 := ((s,0),(0,N p s))
def send (p : Params) (s : ℝ) (z : Plane) := act (mat p s) z+0

theorem coords (z : Plane) : send p s z=(s*z.1,N p s*z.2) := by simp [send,mat,act]
theorem A_pos (h : 1<p.A) (hs : 0<s) : 0<A p s := add_pos zero_lt_one (mul_pos hs (sub_pos.mpr h))
theorem N_pos (h : 1<p.A) (hs : 0<s) : 0<N p s := div_pos (A_pos h hs) (mul_pos hs (zero_lt_one.trans h))
theorem E_ge (h : 1<p.A) (hs : 0<s) (ht : s≤1) : 0≤ε p s := by
  unfold ε N A
  rw [sub_nonneg,le_div_iff₀ hs,le_div_iff₀ (mul_pos hs (zero_lt_one.trans h))]
  linarith only [ht,mul_nonneg (mul_nonneg hs.le (zero_lt_one.trans h).le) (sub_nonneg.mpr ht)]

@[simp] theorem same (h : p.A≠0) : push p 1=p := by simp [push,ε,N,A,h]
@[simp] theorem same_send (h : p.A≠0) (z : Plane) : send p 1 z=z := by simp [coords,N,A,h]

theorem apply_amend (z : Plane) :
    vel (amend p s) z=s • ((vel (model p) z).1+ε p s*(vel (model p) z).2,(vel (model p) z).2) := by
  apply Prod.ext <;> simp [vel,hom,amend,model,Params.t,div_eq_mul_inv] <;> ring

theorem eigen (z : Plane) : det (amend p s) z=s^2*det (model p) z ∧
    tr (amend p s) z=s*(tr (model p) z+ε p s*z.2) := by
  constructor <;> simp [amend,det,tr,model] <;> ring

theorem affine_zeros (hs : 0<s) : zeros (amend p s)=zeros (model p) := by
  ext z
  change vel (amend p s) z=0 ↔ vel (model p) z=0
  rw [apply_amend,smul_eq_zero_iff_right hs.ne']
  constructor
  · intro h
    have he := congrArg Prod.snd h
    have hh := congrArg Prod.fst h
    simp only [Prod.fst_zero,Prod.snd_zero] at he hh
    rw [he,mul_zero,add_zero] at hh
    exact Prod.ext hh he
  intro h
  simp [h]

theorem pushes (h : 1<p.A) (hs : 0<s) :
    Pushes (mat p s) 0 (amend p s) (model (push p s)) := by
  have hn := N_pos h hs
  have hh : s*p.A*N p s=A p s := mul_div_cancel₀ _ (mul_pos hs (zero_lt_one.trans h)).ne'
  apply Binest.push_vel (by simp [Affine.determinant,wedge,mat,hs.ne',hn.ne'])
  intro z
  rw [apply_amend]
  apply Prod.ext <;> simp [model,vel,hom,mat,act,push,Params.t,div_eq_mul_inv]
  · unfold ε A
    generalize (1+2*p.q)⁻¹=t
    field_simp;ring
  linear_combination -(1+2*p.q)⁻¹*hh

theorem toward (h : 1<p.A) (hs : 0<s) (ht : s≤1) (z : Plane) :
    0≤wedge (vel (amend p s) z) (vel (model p) z) := by
  rw [apply_amend]
  have hr := mul_nonneg (mul_nonneg hs.le (E_ge h hs ht)) (sq_nonneg (vel (model p) z).2)
  unfold wedge;dsimp;linarith only [hr]

theorem invariant_rate (h : 1<p.A) (hs : 0<s) :
    (push p s).C*(push p s).A^2/((push p s).A-1)^4=p.C*p.A^2/(p.A-1)^4 := by
  have ht := (A_pos h hs).ne'
  have hu := (zero_lt_one.trans h).ne'
  simp only [push,N,show A p s-1=s*(p.A-1) by unfold A;ring]
  have hv := (sub_pos.mpr h).ne'
  field_simp

end Chambers.Ascend.Basin.Shear