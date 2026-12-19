import SkiesWaveUniform261
import SkiesWaveChart261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave
open Chambers.Affine Trine Wheel Lift
open Jet.Patch (line)
def Dxy (C z u h j:ℝ):Plane:=(C*((j*(1+z)-u*h)/(1+z)^2-h),-h/(C*(1+z)^2))
def O (p C:ℝ) (x:Box) (e l:ℝ) (q:Plane):Plane:=
  xy C (top p x (Z C q) l) (run p x e (Z C q) (speed C q) l)
def out (p C:ℝ) (x:Box) (e l:ℝ):Plane→Plane:=O p C x e l ∘ flipY
def vec (p C:ℝ) (x:Box) (e l z u j n:ℝ):Plane:=
  Dxy C (top p x z l) (run p x e z u l)
    (top' p x z l*(n*C*u)) (coef p x z l*(-n*C*j/(1+z))-l*ψ' p x e z u*(n*C*u))
variable {p C e l z u h j n s t:ℝ} {x y:Box} {P:ℝ→Plane}
theorem entry (hc:0<C) (hz:0<1+z) (he:P t=xy C z u)
    (hP:HasDerivAt P ((-n) • flow C z u j) t):
    HasDerivAt (Z C ∘ P) (n*C*u) t ∧ HasDerivAt (speed C ∘ P) (-n*C*j/(1+z)) t:=by
  have hd:1+C*(P t).2≠0:=by rw [he,ypos hc hz];positivity
  have hA:HasDerivAt (fun t=>(P t).1) ((-n) • flow C z u j).1 t:=hP.fst
  have hB:HasDerivAt (fun t=>(P t).2) ((-n) • flow C z u j).2 t:=hP.snd
  have hZ:HasDerivAt (Z C ∘ P) (n*C*u) t:=by
    apply (((hasDerivAt_const t (1:ℝ)).div ((hB.const_mul C).const_add 1) hd).sub_const 1).congr_deriv
    dsimp;rw [he,ypos hc hz]
    unfold flow;dsimp;field_simp;ring
  refine ⟨hZ,?_⟩
  apply ((hZ.const_add 1).mul ((hA.div_const C).add hZ)).congr_deriv
  dsimp;rw [he,encodeZ hc hz]
  unfold xy flow;dsimp;field_simp;ring
theorem exit {A B:ℝ→ℝ} (hc:0<C) (hz:0<1+A t) (ha:HasDerivAt A h t) (hb:HasDerivAt B j t):
    HasDerivAt (fun v=>xy C (A v) (B v)) (Dxy C (A t) (B t) h j) t:=by
  have hd:=ha.const_add 1
  apply ((((hb.div hd hz.ne').sub ha).const_mul C).prodMk (ha.neg.div (hd.const_mul C) (mul_pos hc hz).ne')).congr_deriv
  unfold Dxy;ext <;>dsimp ;field_simp;ring
theorem changeD (hc:0<C) (hz:0<1+z) (he:P t=xy C z u) (hg:G x z≠0) (ht:0<1+top p x z l)
    (hP:HasDerivAt P ((-n) • flow C z u j) t):
    HasDerivAt (O p C x e l ∘ P) (vec p C x e l z u j n) t:=by
  obtain ⟨hZ,hU⟩:=entry hc hz he hP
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
theorem counter (f:Coeff) (a:Plane):vel (Sct.reverse f) (flipY a)=flipY (-vel f a):=by
  unfold Sct.reverse vel
  rw [reflect_hom,show hom (-f) a 1= -hom f a 1 from Node.neg_vel _ _]
theorem down {w:ℝ→Space} {f:Coeff} (hw:Trajectory (Sct.reverse f) w) (ht:0<(w t).2):
    HasDerivAt (flipY ∘ affine ∘ w) (-(w t).2 • vel f (flipY (affine (w t)))) t:=by
  have hd:=hw.affine_rate ht.ne'
  have hx:=counter f (flipY (affine (w t)))
  rw [flipY_twice] at hx
  rw [hx] at hd
  have hA:HasDerivAt _ ((w t).2 • flipY (-vel f (flipY (affine (w t))))).1 t:=hd.fst
  have hB:HasDerivAt _ ((w t).2 • flipY (-vel f (flipY (affine (w t))))).2 t:=hd.snd
  apply (hA.prodMk hB.neg).congr_deriv
  ext <;>dsimp [flipY] <;>ring
end Chambers.Skies.Median.Coast.Wave