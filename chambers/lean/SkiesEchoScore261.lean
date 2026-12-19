import SkiesEchoCalculus261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave.Echo
open Jet.Patch (line)
def scale (p:ℝ) (x:Box) (z l:ℝ):=1-l*φ p x z
def coef (p:ℝ) (x:Box) (z l:ℝ):=1-l*χ p x z
def top (p:ℝ) (x:Box) (z l:ℝ):=z-l*((1+z)*φ p x z)
def run (p:ℝ) (x:Box) (e z u l:ℝ):=u-l*ψ p x e z u
def top' (p:ℝ) (x:Box) (z l:ℝ):=1-l*(φ p x z+(1+z)*φ' p x z)
def signed (p:ℝ) (x:Box) (e z u l:ℝ) (y:Box) (s h:ℝ):=
  -(top' p x z l*u*(W p y (top p x z l) (run p x e z u l)+s*run p x e z u l)-
    scale p x z l*run p x e z u l*
      (coef p x z l*(W p (line y (drive p x) l) z u+h*u)+l*((1+z)*u*ψ' p x e z u)))
variable {p z u e l:ℝ} {x:Box}
theorem same (p:ℝ) (x:Box) (e z u:ℝ) (y:Box):signed p x e z u 0 y 0 0=0:=by
  simp [signed,top,run,scale,top',coef]
theorem top_scale (p:ℝ) (x:Box) (z l:ℝ):1+top p x z l=(1+z)*scale p x z l:=by
  unfold top scale;ring
theorem topD (h:G x z≠0):HasDerivAt (fun z=>top p x z l) (top' p x z l) z:=by
  have hi:=hasDerivAt_id' z
  apply (hi.sub (((hi.const_add 1).mul (Dφ (p:=p) h)).const_mul l)).congr_deriv
  unfold top';ring
theorem runD {A B:ℝ→ℝ} {u v s:ℝ} (ha:HasDerivAt A u s) (hb:HasDerivAt B v s) (hc:G x (A s)≠0):
    HasDerivAt (fun q=>run p x e (A q) (B q) l) (coef p x (A s) l*v-l*ψ' p x e (A s) (B s)*u) s:=by
  apply (hb.sub ((Dψ (p:=p) (e:=e) ha hb hc).const_mul l)).congr_deriv
  unfold coef;ring
theorem momentum (h:Force p x) (hG:G x z≠0):
    HasDerivAt (fun l=>signed p x e z u l x 0 0) (press p x e z u) 0:=by
  have hm (A B:ℝ):HasDerivAt (fun l:ℝ=>A-l*B) (-B) 0:=by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const B).const_sub A)
  have ht:HasDerivAt (top p x z) (-((1+z)*φ p x z)) 0:=hm _ _
  have hr:HasDerivAt (run p x e z u) (-ψ p x e z u) 0:=hm _ _
  have hf:HasDerivAt (scale p x z) (-φ p x z) 0:=hm _ _
  have hg:HasDerivAt (coef p x z) (-χ p x z) 0:=hm _ _
  have hd:HasDerivAt (top' p x z) (-(φ p x z+(1+z)*φ' p x z)) 0:=hm _ _
  have hi:=((hd.mul_const u).mul (Dw (p:=p) (x:=x) ht hr))
  have hj:=(hf.mul hr).mul ((hg.mul (Dt h z u)).add ((hasDerivAt_id' (0:ℝ)).mul_const ((1+z)*u*ψ' p x e z u)))
  simp only [signed,zero_mul,add_zero]
  apply (hi.sub hj).neg.congr_deriv
  simp only [Pi.mul_apply,Pi.add_apply,along,Jet.Patch.line_zero,top,run,scale,coef,top',zero_mul,sub_zero]
  rw [show press p x e z u= -work p x e z u by rw [identity h hG,neg_neg]]
  unfold work;ring
end Chambers.Skies.Median.Coast.Wave.Echo