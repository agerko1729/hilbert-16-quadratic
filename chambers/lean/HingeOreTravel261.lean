import HingeOreFrame261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
variable {d t s k l h:ℝ}
variable {R ε:ℝ} {P:ℝ→Coeff} {a b:Coeff}
open Skies.Median.Haven (Bare)
namespace Ore
variable {A B D W N:ℝ}

def roll (y t:ℝ):=max (min 1 y) (1+(y-1)*t)
theorem rolling (hy:0<y) (t:ℝ):0<roll y t:=(lt_min zero_lt_one hy).trans_le (le_max_left ..)
theorem pull (hf:Weak f) (hy:0<y) (hs:0<s) (h:Pushes (triangle x y) 0 (s • f) g):
    Reached g→Reached f:=by
  let Q t:=triangle (t*x) (roll y t)
  let P t:=change (Q t) 0 (roll s t • f)
  have hn(t:ℝ):determinant (Q t)≠0:=by dsimp only [Q];rw [area];exact (rolling hy t).ne'
  have hc:Continuous P:=change_cont (by unfold Q triangle roll;fun_prop) continuous_const
    (by unfold roll;fun_prop) hn
  have hz(t:ℝ):Active (P t):=(moved (slow hf (rolling hs t)) (rolling hy t)
    (change_spec (Q t) 0 _ (hn t))).active
  have hp:P 1=g:=by
    have he(z:ℝ):roll z 1=z:=by simp [roll]
    simp only [P,Q,one_mul,he]
    exact (change_spec _ _ _ h.nonsingular).unique h
  have ht:P 0=f:=by
    have he(z:ℝ):roll z 0=1:=by simp [roll]
    simp only [P,Q,zero_mul,he,one_smul,show triangle 0 1=Id2 from rfl,change_id]
  rw [←hp,←ht]
  exact transfer isPreconnected_univ hc.continuousOn (fun t _=>hz t) (mem_univ _) (mem_univ _)
def standard (f:Coeff):=F (f 4) (-f 5) (-f 10) (f 11+1)
theorem shape (hf:Weak f) (hd:det f 0=1) (ht:act (jac f 0) (1,0)=(0,1)):f=standard f:=by
  have he:=hf.2.1
  have ha:=hf.1.hot.1
  have hb:=hf.1.axis.zero
  simp [jac,act,Prod.ext_iff] at ht
  simp [vel,hom,pole,Prod.ext_iff,ht.1,ht.2] at ha hb
  simp [tr,det,ht.1,ht.2] at he hd
  ext i;fin_cases i <;>simp [F,standard] <;>linarith
def StandardAll:Prop:=∀A B D W,Open A B D W→Inlet (F A B D W)→Reached (F A B D W)
theorem solves (h:StandardAll):WeakAll:=by
  intro f hf
  let s:=1/Real.sqrt (det f 0)
  have hp:=hf.1.room.det
  have hs:0<s:=by unfold s;positivity
  let g:=s • f
  have hg:=slow hf hs
  have hd:det g 0=1:=by rw [show g=s • f from rfl,smul_det,show s=1/Real.sqrt (det f 0) from rfl,div_pow,Real.sq_sqrt hp.le,one_pow,one_div,inv_mul_cancel₀ hp.ne']
  have hy:0<g 7:=by simpa [g,jac] using hg.1.axis.2.2
  let M:=triangle (-g 1/g 7) (1/g 7)
  let k:=change M 0 g
  have ha:Pushes M 0 g k:=change_spec M 0 g (by dsimp only [M];rw [area];positivity)
  have hk:=moved hg (one_div_pos.mpr hy) ha
  apply pull hf (one_div_pos.mpr hy) hs ha
  have hj:det k 0=1:=by simpa only [act_zero,add_zero,hd] using (ha.eigenvalues 0).2
  have he:=congrArg (fun N=>act N (1,0)) (ha.derivative 0)
  have hx:act M (1,0)=(1,0):=by simp [act,M,triangle]
  rw [act_zero,add_zero,act_comp,act_comp,hx] at he
  have ht:act (jac k 0) (1,0)=(0,1):=by
    rw [he]
    ext <;>simp [act,jac,M,triangle,hy.ne']
  have hh:=shape hk hj ht
  change k=standard k at hh
  change Weak k at hk
  rw [hh] at hk ⊢
  exact h _ _ _ _ (land.mp hk.1) hk.2.2

end Ore

end Chambers.Hinge
