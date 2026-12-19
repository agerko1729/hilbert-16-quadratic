import SurgeTrack261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {m:Plane} {r:Slice}
open FourCycles Confinement One.Stable Ascend
variable {f:Coeff} {x:ℝ} {G:Set Plane}
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
namespace Fold
open Ascend.Basin.Shove (Key)
variable {v:Key} {t:ℝ}
namespace Curve
private def eqn (v : Coeff × Plane) : Plane := vel v.1 v.2
private theorem smooth : ContDiff ℝ 1 eqn := by unfold eqn vel hom;fun_prop
private def A (f : Coeff) (p : Plane) : ℝ := f 1 + 2*f 3*p.1 + f 4*p.2
private def B (f : Coeff) (p : Plane) : ℝ := f 2 + f 4*p.1 + 2*f 5*p.2
private def C (f : Coeff) (p : Plane) : ℝ := f 7 + 2*f 9*p.1 + f 10*p.2
private def D (f : Coeff) (p : Plane) : ℝ := f 8 + f 10*p.1 + 2*f 11*p.2

private theorem det_eq (f : Coeff) (p : Plane) :
    det f p = A f p * D f p - B f p * C f p := rfl

private theorem rate (a b c d e k x y u v : ℝ) :
    HasDerivAt (fun t : ℝ => a + b*(x+t*u) + c*(y+t*v) + d*(x+t*u)^2 +
      e*(x+t*u)*(y+t*v) + k*(y+t*v)^2)
      ((b+2*d*x+e*y)*u + (c+e*x+2*k*y)*v) 0 := by
  have X := ((hasDerivAt_id (0:ℝ)).mul_const u).const_add x
  have Y := ((hasDerivAt_id (0:ℝ)).mul_const v).const_add y
  have L := ((X.const_mul b).const_add a).add (Y.const_mul c)
  have M := (L.add ((X.pow 2).const_mul d)).add ((X.const_mul e).mul Y)
  convert! M.add ((Y.pow 2).const_mul k) using 1
  simp only [id_eq, Nat.cast_ofNat]
  ring

private theorem derivative (f : Coeff) (p v : Plane) :
    fderiv ℝ eqn (f,p) (0,v) =
      (A f p * v.1 + B f p * v.2, C f p * v.1 + D f p * v.2) := by
  have hr := ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p
  have hh := (hasDerivAt_const (0:ℝ) f).prodMk hr
  have hd := (smooth.differentiable one_ne_zero (f,p)).hasFDerivAt
  have he := hd.comp_hasDerivAt_of_eq 0 hh (by simp)
  have h₁ := rate (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) p.1 p.2 v.1 v.2
  have h₂ := rate (f 6) (f 7) (f 8) (f 9) (f 10) (f 11) p.1 p.2 v.1 v.2
  change HasDerivAt (fun t : ℝ => vel f (p + t • v)) _ _ at he
  simp only [vel,hom,one_pow,mul_one,one_smul] at he
  exact he.unique (h₁.prodMk h₂)

private def jacInv (f : Coeff) (p : Plane) : Plane →L[ℝ] Plane where
  toFun v := ((D f p * v.1 - B f p * v.2)/det f p,
              (A f p * v.2 - C f p * v.1)/det f p)
  map_add' u v := by ext <;> simp <;> ring
  map_smul' c v := by ext <;> simp <;> ring
  cont := by fun_prop

private theorem invertible {f : Coeff} {p : Plane} (h : det f p ≠ 0) :
    ((fderiv ℝ eqn (f,p)).comp (ContinuousLinearMap.inr ℝ Coeff Plane)).IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := jacInv f p)
  · apply ContinuousLinearMap.ext
    intro v
    change fderiv ℝ eqn (f,p) (0,(jacInv f p) v) = v
    rw [derivative]
    ext <;> simp [jacInv] <;> field_simp <;> rw [det_eq] <;> ring
  · apply ContinuousLinearMap.ext
    intro v
    change (jacInv f p) (fderiv ℝ eqn (f,p) (0,v)) = v
    rw [derivative]
    ext <;> simp [jacInv] <;> field_simp <;> rw [det_eq] <;> ring


theorem branches (hp:vel f m=0) (hd:det f m≠0):
    ∃a:Coeff→Plane,Zeros.Branch f m a ∧ AnalyticAt ℝ a f:=by
  have ht:ContDiff ℝ ω eqn:=by unfold eqn vel hom;fun_prop
  have hm:=ht.contDiffAt (x:=(f,m))
  have hi:=invertible hd
  have hv:=hm.contDiffAt_implicitFunction (by simp) hi
  refine ⟨_,⟨hm.implicitFunction_apply_self (by simp) hi,hv.continuousAt,?_,?_⟩,hv.analyticAt⟩
  · filter_upwards [hm.eventually_apply_implicitFunction (by simp) hi] with g hg
    exact hg.trans hp
  filter_upwards [hm.eventually_apply_eq_iff_implicitFunction (by simp) hi] with v hv h0
  exact hv.mp (h0.trans hp.symm)
end Curve
def recorded (a:Coeff→Plane) (s:Coeff×ℝ):Key:=((s.1,a s.1),s.2)
theorem ready {a:Coeff→Plane} (ha:AnalyticAt ℝ a f):AnalyticAt ℝ (recorded a) (f,x):=
  (analyticAt_fst.prod (ha.comp_of_eq analyticAt_fst rfl)).prod analyticAt_snd
end Fold
end Chambers.Rock.Surge