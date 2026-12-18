import Hopf261

/-! Varying the six quadratic coefficients arbitrarily in oscillator
coordinates while fixing the marked equilibrium and its derivative. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace FourCycles.Focus.General
open FourCycles.Confinement
variable {F : Field} {a : Plane}

theorem invert' (h : ZeroTrace F a) (z : Plane) : frame F a (back F a z) = z := by
  have hk : K F a ≠ 0 := div_ne_zero h.wpos.ne' h.ynz
  ext <;> simp [frame,back] <;> field_simp
  ring

def shape (k : Plane → Plane) : Quad :=
  let u := k (1,0)
  let w := k (0,1)
  let v := k (1,1) - u - w
  ⟨u.1,v.1,w.1,u.2,v.2,w.2⟩

theorem shape_wave (A : Quad) : shape (wave A) = A := by
  cases A
  simp [shape,wave]
  constructor <;> ring

def pull (F : Field) (a : Plane) (A : Quad) :=
  shape (fun z => back F a (wave A (frame F a z)))

theorem pull_wave (F : Field) (a : Plane) (A : Quad) (z : Plane) :
    wave (pull F a A) z = back F a (wave A (frame F a z)) := by
  ext <;> simp [pull,shape,frame,back,wave] <;> ring

theorem pull_mode (h : ZeroTrace F a) : pull F a (mode F a) = original F := by
  have he (z) : back F a (wave (mode F a) (frame F a z)) = wave (original F) z := by
    rw [mode_spec,poly,invert h,invert h]
  rw [pull,funext he,shape_wave]

end FourCycles.Focus.General
namespace Chambers.Hopf
open FourCycles.Confinement (ZeroTrace freq)
open FourCycles.Focus.General (Quad original shape wave pull frame back mode R K)
open Chambers.Affine
variable (f : Coeff) (p : Plane) (A : Quad)

/-- Replace the homogeneous coefficients and compensate in degrees
zero and one by translating the incremental quadratic to the mark. -/
def replace : Coeff :=
  let a := A.p-f 3
  let b := A.q-f 4
  let c := A.r-f 5
  let d := A.u-f 9
  let e := A.v-f 10
  let g := A.w-f 11
  ![f 0+a*p.1^2+b*p.1*p.2+c*p.2^2,f 1-2*a*p.1-b*p.2,f 2-b*p.1-2*c*p.2,A.p,A.q,A.r,
    f 6+d*p.1^2+e*p.1*p.2+g*p.2^2,f 7-2*d*p.1-e*p.2,f 8-e*p.1-2*g*p.2,A.u,A.v,A.w]

theorem replace_zero : vel (replace f p A) p = vel f p := by
  ext <;> simp [replace,vel,hom] <;> ring

theorem replace_jac : jac (replace f p A) p = jac f p := by
  ext <;> simp [replace,jac] <;> ring

theorem replace_tr : tr (replace f p A) p = tr f p := by rw [←trace_jac,replace_jac,trace_jac]

theorem replace_det : det (replace f p A) p = det f p := by
  rw [←determinant_jac,replace_jac,determinant_jac]

theorem replace_start : replace f p (original (field f)) = f := by
  ext i; fin_cases i <;> simp [replace,original,field]

theorem replace_frame : R (field (replace f p A)) p = R (field f) p ∧
    K (field (replace f p A)) p = K (field f) p := by
  have hx : (field (replace f p A)).X.dx p = (field f).X.dx p := by
    simp [field,FourCycles.Poly.dx,replace]; ring
  have hy : (field (replace f p A)).Y.dx p = (field f).Y.dx p := by
    simp [field,FourCycles.Poly.dx,replace]; ring
  simp only [R,K,freq,hx,hy,field_det,replace_det,and_self]

def deform := replace f p (pull (field f) p A)

theorem deform_start (h : ZeroTrace (field f) p) : deform f p (mode (field f) p) = f := by
  rw [deform,FourCycles.Focus.General.pull_mode h,replace_start]

theorem deform_spec (h : ZeroTrace (field f) p) :
    mode (field (deform f p A)) p = A := by
  let F := field f
  let G := field (deform f p A)
  have ht : original G = pull F p A := rfl
  have hm : R G p = R F p ∧ K G p = K F p := replace_frame _ _ _
  have hf : frame G p = frame F p := by funext z; rw [frame,frame,hm.1,hm.2]
  have hb : back G p = back F p := by funext z; rw [back,back,hm.1,hm.2]
  have he (z) : FourCycles.Focus.General.poly G p z = wave A z := by
    rw [FourCycles.Focus.General.poly,ht,hb,hf,FourCycles.Focus.General.pull_wave,
      FourCycles.Focus.General.invert' h,FourCycles.Focus.General.invert' h]
  change shape (FourCycles.Focus.General.poly G p) = A
  rw [funext he,FourCycles.Focus.General.shape_wave]

theorem deform_limit {a b c d e k : ℝ → ℝ} (h : ZeroTrace (field f) p)
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hd : Continuous d) (he : Continuous e) (hk : Continuous k)
    (h₀ : Quad.mk (a 0) (b 0) (c 0) (d 0) (e 0) (k 0) = mode (field f) p) :
    Tendsto (fun t => (deform f p ⟨a t,b t,c t,d t,e t,k t⟩,p))
      (𝓝[>] (0:ℝ)) (𝓝 (f,p)) := by
  have hs : Continuous (fun t => deform f p ⟨a t,b t,c t,d t,e t,k t⟩) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [deform,replace,pull,shape,wave,frame,back] <;> fun_prop
  have ht := ((hs.prodMk (continuous_const (y:=p))).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  rwa [h₀,deform_start f p h] at ht

theorem deform_quad_limit {U : ℝ → Quad} (h : ZeroTrace (field f) p)
    (h₀ : U 0 = mode (field f) p)
    (ha : Continuous (fun t => (U t).p)) (hb : Continuous (fun t => (U t).q))
    (hc : Continuous (fun t => (U t).r)) (hd : Continuous (fun t => (U t).u))
    (he : Continuous (fun t => (U t).v)) (hk : Continuous (fun t => (U t).w)) :
    Tendsto (fun t => (deform f p (U t),p)) (𝓝[>] (0:ℝ)) (𝓝 (f,p)) :=
  deform_limit f p h ha hb hc hd he hk h₀

end Chambers.Hopf
