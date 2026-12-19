import TridentUniform261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Crest
open FourCycles (Params Loop)
open Ascend.Basin (Area Patch code form)
open Chambers.Affine
variable {p:Params} {s z:Plane} {L:Loop p.field} {M:ℝ}

def a (p:Params) (s z:Plane):=p.q*(z.1+s.1)+1-p.A+z.2
def b (p:Params) (s z:Plane):=s.1+p.C*(z.2+s.2)+p.e
def tan (s z:Plane):=(z.1-s.1)/(s.2-z.2)
def vec (p:Params) (s z:Plane) (r:ℝ):Plane:=(a p s z*r-b p s z,s.2*r-z.1)
theorem chord (hs:p.field.eval s=0) (hz:z.2<s.2):
    p.field.eval z=(s.2-z.2) • vec p s z (tan s z):=by
  have hh:=ne_of_gt (sub_pos.mpr hz)
  have hx:=congrArg Prod.fst hs
  have hy:=congrArg Prod.snd hs
  rw [p.field_eval] at hx hy ⊢
  apply Prod.ext <;>simp [vec,a,b,tan] at hx hy ⊢ <;> field_simp
  · linear_combination hx
  linear_combination hy

theorem velocity (hs:p.field.eval s=0) (t:ℝ) (hz:(L.z t).2<s.2):
    HasDerivAt (fun u=>tan s (L.z u))
      (s.2*(tan s (L.z t))^2+(a p s (L.z t)-(L.z t).1)*tan s (L.z t)-b p s (L.z t)) t:=by
  have hh:=ne_of_gt (sub_pos.mpr hz)
  have hv:=L.ode t
  rw [chord hs hz] at hv
  have hx:HasDerivAt (fun u=>(L.z u).1) ((s.2-(L.z t).2)*(vec p s (L.z t) (tan s (L.z t))).1) t := hv.fst
  have hy:HasDerivAt (fun u=>(L.z u).2) ((s.2-(L.z t).2)*(vec p s (L.z t) (tan s (L.z t))).2) t := hv.snd
  have he:=(hx.sub_const s.1).fun_div (hy.const_sub s.2) hh
  unfold tan
  convert he using 1 <;> first | rfl | (simp [vec,tan];field_simp;ring)

def bound (p:Params) (s z:Plane):ℝ:=1+(|a p s z-z.1|+|b p s z|)/s.2
theorem cone (hs:p.field.eval s=0) (hy:0<s.2) (h:∀ z∈range L.z,z.2<s.2 ∧ bound p s z≤M):
    ∀ z∈range L.z, |tan s z|≤M:=by
  have hc:ContinuousOn (tan s) (range L.z):=by
    unfold tan
    exact (continuous_fst.sub continuous_const).continuousOn.div
      (continuous_const.sub continuous_snd).continuousOn (fun z hz=>(sub_pos.mpr (h _ hz).1).ne')
  obtain ⟨w,⟨t,rfl⟩,he⟩:=L.compact.exists_isMaxOn (range_nonempty _) (f:=fun z=>(tan s z)^2) (hc.pow 2)
  have hm:IsLocalMax (fun u=>(tan s (L.z u))^2) t:=.of_forall fun u=>he (mem_range_self u)
  let r:=tan s (L.z t)
  let A:=a p s (L.z t)-(L.z t).1
  let B:=b p s (L.z t)
  obtain ⟨hz,hb⟩:=h _ (mem_range_self t)
  have hl:|r|≤1+(|A|+|B|)/s.2:=by
    by_cases hv:|r|≤1
    · exact hv.trans (le_add_of_nonneg_right (by positivity))
    have hv':1 < |r|:=lt_of_not_ge hv
    have hr:r≠0:=abs_pos.mp (zero_lt_one.trans hv')
    have hd:HasDerivAt (fun u=>tan s (L.z u)) (s.2*r^2+A*r-B) t:=velocity hs t hz
    have hf:=hm.hasDerivAt_eq_zero (hd.fun_pow 2)
    have hx:s.2*r^2+A*r-B=0:=by simpa [mul_eq_zero,show tan s (L.z t)≠0 from hr] using hf
    have hp:|r|≤(|A|+|B|)/s.2:=by
      apply (le_div_iff₀ hy).mpr
      apply le_of_mul_le_mul_right _ (zero_lt_one.trans hv')
      rw [mul_comm |r|,mul_assoc,←pow_two,sq_abs,add_mul,←abs_mul]
      linarith only [hx,le_abs_self B,neg_le_abs (A*r),le_mul_of_one_le_right (abs_nonneg B) hv'.le]
    linarith only [hp]
  intro z h'
  refine le_trans ?_ (hl.trans hb)
  rw [←sq_le_sq₀ (abs_nonneg _) (abs_nonneg _),sq_abs,sq_abs]
  exact he h'
end Chambers.Crest