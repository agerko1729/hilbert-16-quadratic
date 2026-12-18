import ReedChoose261
import StrandRefSplitBound261

/-! Forward motion relative to a scalar
    lower bound on the coefficient e. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Reed
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
open ChamberTimeIntegral (Column)
open Ascend.Motion (col)
variable {L:ℝ→ℝ} {σ:ℝ} {X:Column}
def Allows (v:Site) (L:ℝ→ℝ) (b e:ℝ):=∀ᶠ t in 𝓝[>] (0:ℝ),L (v.2.1+t*b)<v.2.2.1+t*e
theorem easy (h:ContinuousAt L v.2.1) (hi:L v.2.1<v.2.2.1) (b e:ℝ):Allows v L b e:=by
  have hb:ContinuousAt (fun t:ℝ=>v.2.1+t*b) 0:=by fun_prop
  have he:ContinuousAt (fun t:ℝ=>v.2.2.1+t*e) 0:=by fun_prop
  have hh:ContinuousAt L (v.2.1+(0:ℝ)*b):=by simpa
  have hk:ContinuousAt (fun t:ℝ=>L (v.2.1+t*b)) 0:=hh.comp (f:=fun t=>v.2.1+t*b) (x:=0) hb
  exact (hk.eventually_lt he (by simpa using hi)).filter_mono nhdsWithin_le_nhds
def Restricts (v:Site) (L:ℝ→ℝ):=
    (∀ b e,Allows v L b e) ∨ (Dry v ∧ (∃ e,Allows v L 1 e) ∧ (circuit (F v) →
      ChamberCoercive.Large v.1.1 v.2.1 ∧ ∀ t j,ChamberPhysicalRank.decreasing (decode v) t j →
        Allows v L (ChamberTimeIntegral.step (decode v) t j).A (ChamberTimeIntegral.step (decode v) t j).e))
structure Heading (v:Site) (a:Site→Plane) (x:ℝ) (L:ℝ→ℝ) (σ:ℝ) (X:Column):Prop where
  gain:0<X.A
  pass:Allows v L X.A X.e
  pressure:σ*col (D a) (0,vector X) (x,v)<0
  dry:Frees v (vector X)
  clear:Clears v (vector X)

def lift (a:Site→Plane) (v:Site) (x:ℝ) (X:Column):=col (D a) (0,vector X) (x,v)
theorem lift_linear (b e j:ℝ):lift a v x ⟨b,e,j⟩=
    b*lift a v x ChamberTimeIntegral.aDir+e*lift a v x ChamberTimeIntegral.eDir+j*lift a v x ChamberTimeIntegral.jDir:=by
  have he:((0,vector ⟨b,e,j⟩):Node)=b • (0,vector ChamberTimeIntegral.aDir)+
    e • (0,vector ChamberTimeIntegral.eDir)+j • (0,vector ChamberTimeIntegral.jDir):=by
    ext <;>simp [vector,ChamberTimeIntegral.aDir,ChamberTimeIntegral.eDir,ChamberTimeIntegral.jDir]
  unfold lift col;rw [he,map_add,map_add,map_smul,map_smul,map_smul];rfl

def tiltDrive:One.Stable.Drive:=⟨0,1,0⟩
theorem tilt_lift (k:Peak v a) (h:Unit a v x):0<lift a v x ChamberTimeIntegral.eDir:=by
  have he(t:ℝ):decode (tilt v t)=tiltDrive.shift (decode v) t:=by simp [tilt,decode,tiltDrive,One.Stable.Drive.shift]
  let m:=a ∘ tilt v
  have hm:m 0=a v:=by simp [m]
  have hh:AnalyticAt ℝ m 0:=(show AnalyticAt ℝ a (tilt v 0) by rw [tilt₀];exact k.smooth).comp
    (by apply ContDiffAt.analyticAt;unfold tilt;fun_prop)
  have hd:=h.2
  rw [dr_eq (k.at_hit h.1).differentiableAt,delta_eq h.1.ray k.eval,sub_eq_zero] at hd
  have hu:=One.Stable.Drive.increases (g:=tiltDrive) (p:=decode v) (x:=x) hh ⟨k.well.mode.1,k.q⟩
    (by simp [tiltDrive,One.Stable.Drive.eval]) (by rw [hm,One.Stable.Drive.zero];exact h.1)
    (by rw [hm,One.Stable.Drive.zero];exact hd)
  have hb:= (k.at_hit h.1).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const (0:ℝ) x).prodMk (east_deriv v)) (by simp)
  apply lt_of_lt_of_eq _ hb.deriv
  simpa only [One.Stable.Drive.gap,←he,D,m,comp_def] using hu

theorem free_heading (k:Peak v a) (ha:0<(decode v).α) (hq:Fixed v) (hu:Unit a v x) (hi:¬circuit (F v))
    (hs:Restricts v L) (hσ:σ=1 ∨ σ= -1):∃ X,Heading v a x L σ X:=by
  let E:=ChamberTimeIntegral.eDir
  let J:=ChamberTimeIntegral.jDir
  let A:=ChamberTimeIntegral.aDir
  have hb:0<lift a v x J:=k.bias ha hq hu
  have he:0<lift a v x E:=tilt_lift k hu
  have sign:σ*(-σ)<0:=by rcases hσ with rfl|rfl <;>norm_num
  let j(e:ℝ):=(-σ-lift a v x A-e*lift a v x E)/lift a v x J
  have hv(e:ℝ):j e*lift a v x J= -σ-lift a v x A-e*lift a v x E:=div_mul_cancel₀ _ hb.ne'
  let M(e:ℝ):Column:=⟨1,e,j e⟩
  have hl(e:ℝ):lift a v x (M e)= -σ:=by unfold M;rw [lift_linear];linarith only [hv e]
  have hp(e:ℝ)(h:Allows v L 1 e)(hd:Frees v (vector (M e))):Heading v a x L σ (M e):=
    ⟨one_pos,h,by change σ*lift a v x (M e)<0;rw [hl];exact sign,hd,.inl hi⟩
  rcases hs with hs|⟨hd,⟨e,he⟩,_⟩
  swap;exact ⟨_,hp e he (clear_dry k hd _)⟩
  by_cases hg:∃ y,Wall (decode v) y
  swap;exact ⟨_,hp 0 (hs _ _) ((show Inward (decode v) (M 0) from fun z hz=>(hg ⟨z,hz⟩).elim).frees k.well.mode)⟩
  obtain ⟨y,hy⟩:=hg
  let t:=ChamberResponse.stationary (decode v) (-y)
  let e:=(t*lift a v x J-σ-lift a v x A-1)/(lift a v x E+y*lift a v x J)
  have hh:e*(lift a v x E+y*lift a v x J)=t*lift a v x J-σ-lift a v x A-1:=
    div_mul_cancel₀ _ (add_pos he (mul_pos hy.1 hb)).ne'
  have ht:0<changeR (decode v) (M e) (-y):=by
    apply pos_of_mul_pos_left _ hb.le
    change 0<(1*t+e*(-y)+j e)*lift a v x J
    linarith only [hh,hv e]
  exact ⟨_,hp e (hs _ _) ((hy.inward k.well ht).frees k.well.mode)⟩

end Chambers.Sct.Jump.Reed
