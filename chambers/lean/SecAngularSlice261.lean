import SecCubicFactor261
import SecStartAngle261

/-! Selection of the definite angular factor in a
family whose horizontal secant is transverse. -/
open Set
noncomputable section
namespace Chambers.SecPair.Angle
open Gauge Chambers.Affine
variable (f : Coeff)
def a := (f 3-f 10)/f 9
def b := (f 11-f 4)/f 9
def c := -f 5/f 9
def D := Cardano.D (a f) (b f) (c f)
def x := Cardano.x (a f) (b f) (c f)
def u := Cardano.u (a f) (b f) (c f)
def r := Cardano.r (a f) (b f) (c f)
def view : Slice := (f,(x f,u f))
def K := (view f).slope

variable {f}
theorem exact_delta (hf : f 9≠0) : delta f= -108*(f 9)^4*D f := by
  have he := Cardano.delta_eq (a f) (b f) (c f)
  rw [show -108*(f 9)^4*D f=(f 9)^4*(-108*D f) by ring,D,←he]
  unfold a b c delta Binary.delta;field_simp;ring

theorem coeff (hf : f 9≠0) (hd : 0≤D f) :
    f 10-f 3= -(x f+r f)*f 9 ∧ f 11-f 4=(u f+x f*r f)*f 9 ∧ -f 5= -r f*u f*f 9 := by
  have h₁ : x f+r f=a f := by unfold x r Cardano.x;ring
  have h₂ : u f+x f*r f=b f := by unfold x u r Cardano.u;ring
  have h₃ : c f= -r f*u f := Cardano.last hd
  rw [h₁,h₂,←h₃]
  simp [a,b,c,neg_mul,hf]

theorem angular (hf : f 9≠0) (hd : 0≤D f) (p : Plane) :
    ang f p=f 9*(p.1-r f*p.2)*(p.1^2-x f*p.1*p.2+u f*p.2^2) := by
  obtain ⟨h₁,h₂,h₃⟩ := coeff hf hd
  rw [ang_cubic,h₁,h₂,h₃]
  unfold Binary.cubic;ring

theorem fitting (hf : f 9≠0) (hd : 0≤D f) : fits f (L (x f) (u f) 1) := by
  refine ⟨f 9,-r f*f 9,fun p => ?_⟩
  rw [angular hf hd,wedge_eq];ring

theorem on (hf : f 9≠0) (hd : delta f<0) : 0<D f := by
  rw [exact_delta hf] at hd
  exact pos_of_mul_neg_right hd (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))

theorem fixed {y v : ℝ} (hf : f 9≠0) (hd : 0<D f) (hu : y^2<4*v) (hfit : fits f (L y v 1)) :
    view f=(f,(y,v)) := by
  obtain ⟨A,B,h⟩ := hfit
  have g (p : Plane) : f 9*(p.1-r f*p.2)*(p.1^2-x f*p.1*p.2+u f*p.2^2)=
      (p.1^2-y*p.1*p.2+v*p.2^2)*(A*p.1+B*p.2) := by
    rw [←angular hf hd.le,h,wedge_eq,one_mul]
  have hA : A=f 9 := by simpa using (g (1,0)).symm
  have h₁ : 0<(r f)^2-y*r f+v := by nlinarith only [hu,sq_nonneg (2*r f-y)]
  have hB : B= -f 9*r f := by
    have he := g (r f,1)
    simp [hA,h₁.ne'] at he
    linarith only [he]
  have he (z : ℝ) (hz : z≠r f) : z^2-x f*z+u f=z^2-y*z+v := by
    have hh := g (z,1)
    rw [hA,hB] at hh
    apply mul_left_cancel₀ (mul_ne_zero hf (sub_ne_zero.mpr hz))
    linear_combination hh
  have h₁ := he (r f+1) (by linarith)
  have h₂ := he (r f-1) (by linarith)
  have hy : x f=y := by linarith only [h₁,h₂]
  rw [hy] at h₁
  exact Prod.ext rfl (Prod.ext hy (show u f=v by linarith only [h₁]))

theorem cont (hf : f 9≠0) : ContinuousAt view f ∧ ContinuousAt D f := by
  have ha : ContinuousAt a f := by unfold a;fun_prop (disch:=assumption)
  have hb : ContinuousAt b f := by unfold b;fun_prop (disch:=assumption)
  have hc : ContinuousAt c f := by unfold c;fun_prop (disch:=assumption)
  have hd : ContinuousAt D f := by unfold D Cardano.D Cardano.p Cardano.q;fun_prop
  have hq : ContinuousAt (fun f => Cardano.q (a f) (b f) (c f)) f := by unfold Cardano.q;fun_prop
  have hr : ContinuousAt r f :=
    ((Cardano.root_cont.continuousAt.comp (hq.add hd.sqrt)).add
      (Cardano.root_cont.continuousAt.comp (hq.sub hd.sqrt))).add (ha.div_const 3)
  have hx : ContinuousAt x f := ha.sub hr
  have hu : ContinuousAt u f := hb.sub (hx.mul hr)
  exact ⟨continuousAt_id.prodMk (hx.prodMk hu),hd⟩

theorem fixed_view {w : Slice} (h : w.Valid) (hf : w.f 9≠0) : view w.f=w :=
  fixed hf (on hf (Node.factored_delta h.fact (definite h.hd) h.inf)) h.hd h.fits

end Chambers.SecPair.Angle
