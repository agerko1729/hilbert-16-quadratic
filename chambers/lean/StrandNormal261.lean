import StrandFrame261

/-! Conjugate a physical quadratic field
    to a diagonal saddle with expanding rate one. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Strand
open Chambers.Affine

abbrev Site := Coeff×Plane
def mat (u:Site):=Affine.jac u.1 u.2
def A (u:Site):=basis (mat u)
def spur (u:Site):=rateP (mat u)
def loss (u:Site):=rateN (mat u)
def back (u:Site):=(spur u)⁻¹ • Affine.inv (A u)
def pull (u:Site) (z:Plane):=act (back u) (hom u.1 (act (A u) z) 0)
def pack (g:Plane→ℝ):Quad:=(g (1,0),g (1,1)-g (1,0)-g (0,1),g (0,1))
def normField (u:Site):Normal:=(-loss u/spur u,pack (Prod.fst ∘ pull u),pack (Prod.snd ∘ pull u))
theorem unpack (u:Site) (z:Plane):
    (poly (normField u).2.1 z.1 z.2,poly (normField u).2.2 z.1 z.2)=pull u z:=by
  ext <;>simp [normField,pack,pull,poly,act,hom] <;>ring
theorem normal (u:Site) (z:Plane) : flow (normField u) z=
    (z.1,loss u/spur u*z.2)+pull u z:=by
  rw [←unpack u z];ext <;>simp [flow,normField,neg_div]
theorem mat_smooth:ContDiff ℝ ω mat:=by unfold mat Affine.jac;fun_prop
variable {u:Site}
namespace Good
variable (h:Good (mat u))
include h
theorem ratio:0<(normField u).1:=div_pos (neg_pos.mpr h.below) h.above
theorem at_spur:AnalyticAt ℝ spur u:=h.analyticP.comp mat_smooth.contDiffAt.analyticAt
theorem at_loss:AnalyticAt ℝ loss u:=h.analyticN.comp mat_smooth.contDiffAt.analyticAt
theorem at_A:AnalyticAt ℝ A u:=h.analytic.comp mat_smooth.contDiffAt.analyticAt
theorem at_back:AnalyticAt ℝ back u:=by
  have hn:spur u≠0:=h.above.ne'
  have hi:determinant (A u)≠0:=h.free
  have he : ContDiffAt ℝ ω Affine.inv (A u):=by
    unfold Affine.inv determinant wedge adj at *
    fun_prop (disch:=assumption)
  exact ((h.at_spur.contDiffAt.inv hn).smul (he.comp _ h.at_A.contDiffAt)).analyticAt
theorem at_normal:AnalyticAt ℝ normField u:=by
  have hn:spur u≠0:=h.above.ne'
  have hz (z:Plane):ContDiff ℝ ω (fun w:Matrix2×Matrix2×Coeff=>act w.1 (hom w.2.2 (act w.2.1 z) 0)):=by
    unfold act hom;fun_prop
  have hh (z:Plane) : ContDiffAt ℝ ω (fun v=>pull v z) u:=
    (hz z).contDiffAt.comp u (h.at_back.contDiffAt.prodMk (h.at_A.contDiffAt.prodMk contDiffAt_fst))
  apply ContDiffAt.analyticAt
  have h₁:=hh (1,0)
  have h₂:=hh (0,1)
  have h₃:=hh (1,1)
  exact (h.at_loss.contDiffAt.neg.div h.at_spur.contDiffAt hn).prodMk
    ((h₁.fst.prodMk (((h₃.fst.sub h₁.fst).sub h₂.fst).prodMk h₂.fst)).prodMk
      (h₁.snd.prodMk (((h₃.snd.sub h₁.snd).sub h₂.snd).prodMk h₂.snd)))
theorem cancel (z:Plane):spur u • act (A u) (act (back u) z)=z:=by
  have he:act (back u) z=(spur u)⁻¹ • act (Affine.inv (A u)) z:=by ext <;>simp [back,act] <;>ring
  rw [he,act_scale,act_inv (A u) z (show determinant (A u)≠0 from h.free),smul_smul,mul_inv_cancel₀ (show spur u≠0 from h.above.ne'),one_smul]
theorem conjugate (z:Plane) (he:vel u.1 u.2=0):spur u • act (A u) (flow (normField u) z)=vel u.1 (u.2+act (A u) z):=by
  have hv(v:Plane):vel u.1 (u.2+v)=act (mat u) v +hom u.1 v 0:=by
    have hv':vel u.1 (u.2+v)=vel u.1 u.2+act (mat u) v+hom u.1 v 0:=by
      ext <;>simp [vel,hom,act,mat,Affine.jac] <;>ring
    simpa [he] using hv'
  have hs:spur u • (z.1,loss u/spur u*z.2)=(spur u*z.1,loss u*z.2):=by
    have hp:spur u≠0:=h.above.ne'
    ext <;>simp;field_simp
  rw [hv,normal,act_add,smul_add,pull,h.cancel,←act_scale,hs]
  exact congrArg (fun x=>x+hom u.1 (act (A u) z) 0) (h.frame z).symm
end Good
end Chambers.Strand
