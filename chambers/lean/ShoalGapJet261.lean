import ShoalPatch261
/-! The unscaled section gap divided twice by radius
    and once by the transverse trace parameter. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open Fade (Quint score axis Domain tower canvas cap ink paint above alpha_paint is_tower)

open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
open ChamberWeakWall (Wall)
variable {p:Params} {z:Space}
namespace Patch
open RootsChart (coeff cut Smooth cut_smooth)
variable (k:Peak v a) (hq:Quint v) (H:Signed (decode v).field (a v))
include k hq
theorem weakjet:∀ᶠ w in 𝓝 (base v),(∀ i<2,RootsChart.coeff i (fun r=>gap H ((w,r),0))=0) ∧
    W H (w,0)=turnTime (decode (page w)).field (Focus.mark (decode (page w)))*
    (Focus.w (decode (page w))/Focus.w (decode (page w))^2*Focus.d4 (Focus.modes (decode (page w)))):=by
  have ht:=((works k.q).prodMk k.smooth.continuousAt).tendsto.comp (page_tends k hq)
  have hh:=ht.eventually (Chambers.Hopf.jet_lyap (f:=F v) H)
  filter_upwards [hh,sheet k hq] with w hh hw
  let p:=decode (page w)
  let A:=(F (page w),Focus.mark p)
  have hi: ((fun x:Site=>(F x,a x)) ∘ page) w=A:= by simp only [comp_apply,hw.1];rfl
  rw [hi] at hh
  have hz:vel A.1 A.2=0:=(Ascend.evalu ..).symm.trans hw.2.1.eval
  have hj (i:ℕ):RootsChart.coeff i (fun r=>gap H ((w,r),0))=Chambers.Hopf.jet (f:=F v) H A i:=by
    change RootsChart.coeff i (fun r=>Signed.gap H ((Flow.coefficients p.field,a (page w)),r))=_
    rw [hw.1];rfl
  change (∀i<2,RootsChart.coeff i (fun r=>gap H ((w,r),0))=0) ∧
    RootsChart.coeff 2 (fun r=>gap H ((w,r),0))=turnTime p.field (Focus.mark p)*(Focus.w p/Focus.w p^2*Focus.d4 (Focus.modes p))
  have hf:Focus.Weak p:=hw.2.1
  by_cases hd:Focus.d4 (Focus.modes p)=0
  · have hp:p.pStar<p.p:=(Fade.star hf.pos (show 0<p.q from hw.2.2.1)).mpr hw.2.2.2.2.2.1
    obtain ⟨P,_⟩:=hf.quintic (hf.d4_iff.mp hd) hp.ne'
    have hg:=hh 4 P hz hf.zt
    constructor
    · intro i hi;rw [hj,hg i (by omega),zero_pow (by omega),zero_mul]
    rw [hj,hg 2 (by omega),zero_pow (by omega),zero_mul,hd,mul_zero,mul_zero]
  let P:=hf.certificate (Focus.jet4 _) hd
  have hg:=hh 2 P hz hf.zt
  constructor
  · intro i hi;rw [hj,hg i (by omega),zero_pow (by omega),zero_mul]
  rw [hj,hg 2 le_rfl,Nat.sub_self,pow_zero,one_mul]
  change turnTime p.field (Focus.mark p)*P.c/P.K (0,1)=_
  have he:P.K (0,1)=1:=by simp [P,Focus.Weak.certificate,(Focus.jet4 (Focus.modes p)).k0]
  rw [he,div_one];rfl

omit k hq in
private theorem divided {X : Type} (F : X × ℝ → ℝ) (v : X) (t : ℝ) :
    F (v,t)=F (v,0)+t*cut F (fun _ => 0) (v,t) := by
  by_cases he : t=0
  · simp [he]
  rw [cut,dslope_of_ne _ he,slope_def_field,sub_zero,mul_div_cancel₀ _ he]
  ring

theorem factor:∀ᶠ z in 𝓝 (zero v),gap H z=z.2*J H z+z.1.2^2*W H z.1:=by
  filter_upwards [((continuousAt_fst (p:=zero v)).fst).eventually (weakjet k hq H)] with z hz
  obtain ⟨⟨w,r⟩,d⟩:=z
  have h₀:W₀ H (w,0)=0:=hz.1 0 (by decide)
  have h₁:cut (W₀ H) (fun _=>0) (w,0)=0:=hz.1 1 (by decide)
  have hm:=divided (gap H) (w,r) d
  have he:=divided (W₀ H) w r
  have hf:=divided (cut (W₀ H) (fun _=>0)) w r
  rw [hf,h₁,h₀] at he
  change gap H ((w,r),d)=d*J H ((w,r),d)+r^2*W H (w,r)
  change gap H ((w,r),d)=W₀ H (w,r)+d*J H ((w,r),d) at hm
  rw [hm,he];unfold W;ring
end Patch

end Chambers.Sct.Jump.Shoal
