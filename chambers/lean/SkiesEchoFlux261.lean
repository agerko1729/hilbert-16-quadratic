import SkiesEchoUniform261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave.Echo
open Chambers.Affine Trine Wheel Lift
open Jet.Patch (line)
def O (p C:ℝ) (x:Box) (e l:ℝ) (q:Plane):Plane:=
  xy C (top p x (Z C q) l) (run p x e (Z C q) (speed C q) l)
def out (p C:ℝ) (x:Box) (e l:ℝ):Plane→Plane:=O p C x e l
def vec (p C:ℝ) (x:Box) (e l z u j n:ℝ):Plane:=
  Dxy C (top p x z l) (run p x e z u l)
    (top' p x z l*(-n*C*u)) (coef p x z l*(- -n*C*j/(1+z))-l*ψ' p x e z u*(-n*C*u))
variable {p C e l z u h j n s t:ℝ} {x y:Box} {P:ℝ→Plane}
theorem changeD (hc:0<C) (hz:0<1+z) (he:P t=xy C z u) (hg:G x z≠0) (ht:0<1+top p x z l)
    (hP:HasDerivAt P (n • flow C z u j) t):
    HasDerivAt (O p C x e l ∘ P) (vec p C x e l z u j n) t:=by
  obtain ⟨hZ,hU⟩:=entry (n:= -n) hc hz he (by rw [neg_neg];exact hP)
  have hv:(Z C ∘ P) t=z:=by rw [comp_apply,he,encodeZ hc hz]
  have hw:(speed C ∘ P) t=u:=by rw [comp_apply,he,encodeU hc hz]
  rw [←hv] at hg ht
  have hh:=exit (A:=fun v=>top p x (Z C (P v)) l) (t:=t) hc ht ((topD (p:=p) (l:=l) hg).comp t hZ) (runD (p:=p) (l:=l) (e:=e) hZ hU hg)
  apply hh.congr_deriv
  simp only [comp_apply,he,encodeZ hc hz,encodeU hc hz,vec]
theorem flux (hc:0<C) (hz:0<1+z) (ht:0<1+top p x z l) (hy:Base p y):
    wedge (vel (g p C y s) (xy C (top p x z l) (run p x e z u l)))
      (vec p C x e l z u (W p (line y (drive p x) l) z u+h*u) n)=
        -(n*C^2)*signed p x e z u l y s h/(1+top p x z l)^4:=by
  have hs:scale p x z l=(1+top p x z l)/(1+z):=by rw [top_scale,mul_div_cancel_left₀ _ hz.ne']
  rw [formula hy hc ht]
  unfold wedge flow vec Dxy signed;rw [hs];dsimp;field_simp;ring
end Chambers.Skies.Median.Coast.Wave.Echo