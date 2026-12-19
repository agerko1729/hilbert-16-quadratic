import RockChart261
import AscendBasinWide261
import ForcedRay261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Marina
open Chambers.Affine
variable {f g:Coeff} {m:Plane} {q B C s t x:ℝ} {L:Matrix2}
open FourCycles Ascend Confinement
open Ascend.Basin.Shove (coeff tilted tippedGap)
variable {y k:ℝ}
def pulse (f:Coeff) (m:Plane) (k:ℝ) (z:Plane):=k*tippedGap f m (k*z.1,z.2)
@[simp] theorem pulse_base:pulse f m k (0,x)=k*Confinement.delta (field f) m x:=by simp [pulse,tippedGap,Confinement.delta]
theorem stationary (he:(field f).eval m=0) (t:ℝ):(tilted f t).eval m=0:=by
  rw [Basin.Shove.tilted_eval]
  have hz:vel f m=0:=(field_eval ..).symm.trans he
  simp [hz,Basin.Shove.force]
theorem beam_cont:Continuous (coeff f):=by
  apply continuous_pi;intro i;fin_cases i <;> simp [coeff] <;> fun_prop
theorem read (he:(field f).eval m=0) (h:HasRay (field f) m x):
    AnalyticAt ℝ (pulse f m k) (0,x):=by
  have hw:HasRay (tilted f 0) m x:=by simpa using h
  have hh:AnalyticAt ℝ (fun z:Plane=>(k*z.1,z.2)) (0,x):=(analyticAt_const.mul analyticAt_fst).prod analyticAt_snd
  exact analyticAt_const.mul (((Basin.Shove.tipped_regular_ray (stationary he 0) hw).1.comp_of_eq hh (by simp)))
theorem rise (he:(field f).eval m=0) (hx:x∈hits (field f) m)
    (hv:0<((field f).eval (launch m x)).2) (hk:k≠0):
    0<deriv (fun t=>pulse f m k (t,x)) 0:=by
  rw [←Basin.Shove.rest f] at he hx hv
  have hp:=Basin.Shove.tipped_increases hv he hx.1 (sub_eq_zero.mp hx.2)
  have hr:AnalyticAt ℝ (fun t:ℝ=>tippedGap f m (t,x)) 0:=
    (Basin.Shove.tipped_regular_ray he hx.1).1.comp (f:=fun t:ℝ=>(t,x)) (analyticAt_id.prod analyticAt_const)
  have ha:=((hr.differentiableAt.hasDerivAt.comp_of_eq 0
     ((hasDerivAt_id' (0:ℝ)).const_mul k) (by simp)).const_mul k)
  change 0<deriv (fun t=>k*((fun u=>tippedGap f m (u,x)) ∘ (fun u=>k*u)) t) 0
  rw [ha.deriv]
  nlinarith only [mul_pos (sq_pos_of_ne_zero hk) hp]
theorem opens (he:(field f).eval m=0) (hx:x∈hits (field f) m)
    (hv:0<((field f).eval (launch m x)).2) (hk:k≠0):
    ∀ᶠ t in 𝓝[>] (0:ℝ),0<pulse f m k (t,x):=by
  have hd:=rise he hx hv hk
  have hz:pulse f m k (0,x)=0:=by rw [pulse_base,hx.2,mul_zero]
  filter_upwards [self_mem_nhdsWithin,
    (eventually_nhdsWithin_sign_eq_of_deriv_pos hd hz).filter_mono nhdsWithin_le_nhds] with t ht hh
  rwa [sub_zero,sign_pos (show 0<t from ht),sign_eq_one_iff] at hh
theorem signed (he:(field f).eval m=0) (hx:x∈hits (field f) m) (hc:Curved (field f) m)
    (hd:deriv (Confinement.delta (field f) m) x=0):
    ∃ k:ℝ,k≠0 ∧ ∀ᶠ y in 𝓝 x,pulse f m k (0,y)≤0:=by
  let P:=Confinement.delta (field f) m
  have ha:AnalyticAt ℝ P x:=((hx.1.regular he).1.sub analyticAt_id)
  have hh:deriv (deriv P) x≠0:=by
    have hh:=hc _ hx hd
    simpa [iteratedDeriv_succ] using hh
  rcases lt_or_gt_of_ne hh with hn|hp
  · exact ⟨1,one_ne_zero,by simpa [P] using ChamberInputs.local_maximum ha hx.2 hd hn⟩
  have hf:deriv (-P)= -deriv P:=by funext i;rw [deriv.neg];rfl
  have hl:=ChamberInputs.local_maximum ha.neg (by simp [P,hx.2])
    (by rw [hf];exact neg_eq_zero.mpr hd) (by rw [hf,deriv.neg];exact neg_neg_of_pos hp)
  exact ⟨-1,by norm_num,by simpa [P] using hl⟩

end Chambers.Rock.Marina
