import SkiesJetRaw261
import SkiesJetCloud261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Jet.Table
open Chambers.Affine Sct Sct.Cut Hold.Wall
variable (P:Table) {x:Plane} {e:ℝ}
theorem static (h:P.Aligned) (x v:Plane):
    P.rawD (act P.map x) (act P.map v)=P.w • act P.map (Lyap.homD P.sec.W (x,1) (v,0)):=by
  let f:=Flux.ray x v
  have he:f 0=x:=by simp [f,Flux.ray]
  have hp:HasDerivAt f v 0:=Flux.ray_deriv ..
  have hh:=P.raw_diff (act_diff P.map hp)
  have hi:=(act_diff P.map (Glide.F_diff P.sec hp)).const_smul P.w
  have hm:(fun t=>P.rawF (act P.map (f t)))=ᶠ[𝓝 0] (fun t=>P.w • act P.map (Glide.F P.sec (f t))):=
    .of_forall (fun t=>by dsimp only;rw [P.eqn h,Glide.force])
  rw [Glide.derivative]
  simpa only [he] using hh.unique (hi.congr_of_eventuallyEq hm)
structure Rate (E:Base) (N:Matrix2) (u:ℝ) : Prop where
  post:act N (1,0)=(P.db,P.db/P.B^2)
  field:∀x,P.rawC (act P.map x)+P.rawD (act P.map x) (act N x)=u • act P.map (vel P.sec.W x)+
    P.w • (act N (vel P.sec.W x)+act P.map (changeAt E x))
def offset (N:Matrix2) (e:ℝ) (x:Plane):=act (inv P.map) (P.carry e (act P.map x)+act N x)
theorem offset_eq (N:Matrix2) (e:ℝ) (x:Plane):
    act P.map (P.offset N e x)=P.carry e (act P.map x)+act N x:=act_inv _ _ P.mp.ne'
theorem offset_c (N:Matrix2) (h:P.h<P.A) (hx:0<(P.place x).1) (hd:P.den (P.place x)≠0):
    ContDiffAt ℝ 1 (P.offset N e) x:=by
  have hm (M:Matrix2) : ContDiff ℝ 1 (act M):=by unfold act;fun_prop
  have he:ContDiffAt ℝ 1 (fun z=>P.carry e (act P.map z)) x:=(P.carry_c h hx hd).comp _ (hm _).contDiffAt
  exact (hm _).contDiffAt.comp _ (he.add (hm N).contDiffAt)
variable {P} {E:Base} {N:Matrix2} {u:ℝ}
theorem Rate.shift (r:P.Rate E N u) (h:P.Wobbles) (hx:0<(P.place x).1) (hd:P.den (P.place x)≠0):
    P.rawU e (act P.map x)=u • act P.map (vel P.sec.W x)+P.w • act P.map (reaction P.sec (P.offset N e) (stage E) x):=by
  let v:=vel P.sec.W x
  let f:=Flux.ray x v
  have he:f 0=x:=by simp [f,Flux.ray]
  have hp:HasDerivAt f v 0:=Flux.ray_deriv ..
  have hr:=(P.offset_c (e:=e) N h.2 hx hd).differentiableAt one_ne_zero
  have hh:=act_diff P.map (hr.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp he.symm)
  have hj:=(P.carry_c (e:=e) h.2 hx hd).differentiableAt one_ne_zero
  have hi:=(hj.hasFDerivAt.comp_hasDerivAt_of_eq 0 (act_diff P.map hp) (congrArg (act P.map) he.symm)).add (act_diff N hp)
  have hk:=hh.unique (hi.congr_of_eventuallyEq (.of_forall (fun t=>P.offset_eq N e (f t))))
  have hs:=P.static h.1 x (P.offset N e x)
  rw [P.offset_eq] at hs
  have hb (w z:Plane):P.rawD (act P.map x) (w+z)=P.rawD (act P.map x) w+P.rawD (act P.map x) z:=by
    ext <;>simp [rawD] <;>ring
  rw [hb] at hs
  unfold rawU
  rw [P.eqn h.1,stage_reaction,act_add,sub_eq_add_neg (changeAt E x),act_add,act_neg,smul_add,smul_add,smul_neg,←hs,
    hk,smul_add,map_smul]
  have hf:=r.field x
  rw [smul_add] at hf
  unfold v at *
  rw [show P.rawC (act P.map x)=_ from eq_sub_of_add_eq hf]
  abel
theorem Rate.score (r:P.Rate E N u) (h:P.Wobbles) (hx:0<(P.place x).1) (hd:P.den (P.place x)≠0):
    P.w^2*determinant P.map*wedge (reaction P.sec (P.offset N e) (stage E) x) (vel P.sec.W x)=
    (P.margin (P.place x).1+e*P.help (P.place x))/(P.place x).1^2:=by
  have he:=P.raw_score (e:=e) h hx hd
  rw [r.shift h hx hd,P.eqn h.1] at he
  unfold place;rw [←he,mul_assoc,←act_wedge]
  simp [wedge];ring
theorem Rate.vertical (r:P.Rate E N u) (ht:P.h<P.A) (he:0<P.h₁ P.B-e*P.b-P.damp P.B*P.db):
    Cut.vertical P.sec (P.offset N e (1,0)):=by
  let v:=P.offset N e (1,0)
  have hd:=P.offset_eq N e (1,0)
  change act P.map v=liftD (P.place (1,0)) (P.lift e (P.place (1,0)))+act N (1,0) at hd
  rw [r.post,P.peg,P.at_post ht e] at hd
  have hx:=congrArg Prod.fst hd
  have hy:=congrArg Prod.snd hd
  unfold act map axis liftD at hx hy
  simp only [Prod.fst_add,Prod.snd_add] at hx hy
  have hg:v.1= -P.y*v.2:=by
    apply mul_left_cancel₀ P.zp.ne';linear_combination -hy
  rw [hg] at hx
  have hv:0<v.2:=by
    apply pos_of_mul_pos_right _ (show 0≤P.z*P.w*(1+P.y^2) from by have:=P.zp;have:=P.wp;positivity)
    linarith only [div_pos he P.big,hx]
  exact ⟨hv,hg.symm ▸ mul_lt_mul_of_pos_right P.base_side.1 hv,hg.symm ▸ mul_lt_mul_of_pos_right P.base_side.2 hv⟩
end Chambers.Skies.Median.Jet.Table