import RichHome261
import SingleReduce261
open Set
noncomputable section
namespace Chambers.Sct.Rich.Convert
open Chambers.Affine
variable {f g : Coeff} {m n : Plane}

theorem extract (hz : vel g 0=0) (hp : vel g (1,0)=0)
    (h : act (jac g 0) (1,0)=(0,1)) (ht : tr g 0=0) (hd : det g 0=1) :
    ∃P:Base, g=P.W := by
  simp [vel,hom,Prod.ext_iff] at hz hp
  simp [act,jac,Prod.ext_iff] at h
  simp [tr,h.1] at ht
  simp [det,h.1,h.2] at hd
  refine ⟨(((1-g 4,-g 11),(g 5+g 10,g 10)),0),?_⟩
  ext i;fin_cases i <;> simp [Base.W,SecWeak.S,Base.a,Base.b,Base.h,Base.d,tr] <;> linarith

def columns (f : Coeff) (m n : Plane) : Matrix2 := (n-m,act (jac f m) (n-m))

theorem direct (ht : tr f m=0) (hd : 0<det f m) (hy : (jac f m).1.2<0) (hn : n≠m) :
    determinant (columns f m n)<0 := by
  have hv : Node.Focus (jac f m) := by rw [Node.Focus,trace_jac,determinant_jac,ht];linarith
  have hh := neg_of_mul_pos_right (hv.sign (sub_ne_zero.mpr hn)) hy.le
  exact hh

theorem normalize (hz : vel f m=0) (hp : vel f n=0) (ht : tr f m=0) (hd : det f m=1)
    (hy : (jac f m).1.2<0) (hn : n≠m) :
    ∃P:Base,Pushes (columns f m n) m P.W f := by
  let A := columns f m n
  have hA := (direct ht (hd.symm ▸ zero_lt_one) hy hn).ne
  let M := inv A
  let u := -act M m
  let g := change M u f
  have k : Pushes M u f g := change_spec _ _ _ (inv_nondegenerate _ hA)
  have k' : Pushes A m g f := by
    apply Binest.push_vel hA
    intro z
    have he := k.forward (act A z+m)
    change vel g (act (inv A) (act A z+m)+ -act (inv A) m)=_ at he
    rw [act_add,add_neg_cancel_right,inv_act _ _ hA] at he
    rw [he,act_inv _ _ hA]
  have hx : act M m+u=0 := add_neg_cancel _
  have ha : act M (n-m)=(1,0) := by
    rw [show n-m=act A (1,0) by ext <;> simp [act,A,columns]]
    exact inv_act _ _ hA
  have hb : act M n+u=(1,0) := by rwa [show act M n+u=act M (n-m) by rw [act_sub,sub_eq_add_neg]]
  have hc : act M (act (jac f m) (n-m))=(0,1) := by
    rw [show act (jac f m) (n-m)=act A (0,1) by simp [act,A,columns]]
    exact inv_act _ _ hA
  have he := congrArg (fun B => act B (n-m)) (k.derivative m)
  simp only [hx,act_comp,ha,hc] at he
  have hi := k.eigenvalues m
  rw [hx,ht,hd] at hi
  obtain ⟨P,eq⟩ := extract (by simpa only [hx,hz,act_zero] using k.forward m) (by rw [←hb,k.forward,hp,act_zero]) he hi.1 hi.2
  exact ⟨P,eq ▸ k'⟩
end Chambers.Sct.Rich.Convert
namespace Chambers.Sct.Rich
open Chambers.Affine Wheel Flank
variable {v:Well}
structure Vessel (v:Well) where
  P:Base
  k:ℝ
  A:Matrix2
  clock:0<k
  mirror:determinant A<0
  frame:Pushes A v.M P.W (k • (-v.F v.seed))
  peg:act A (1,0)+v.M=v.pole v.a
theorem build (h:v.Prime) : Nonempty (Vessel v) := by
  have hw:=h.toBase
  have hs : vel (-v.F v.seed) (v.pole v.a)=0:=by
    rw [Node.neg_vel,neg_eq_zero,←v.cord.2.2.1]
    exact Flank.zero h.unit (v.data.poles hw.roots _).2.2.1
  have hm : vel (-v.F v.seed) v.M=0:=by
    rw [Node.neg_vel,neg_eq_zero,←v.cord.1]
    exact Flank.zero h.unit (v.data.poles hw.roots _).1
  have ht : tr (-v.F v.seed) v.M=0:=by rw [Node.neg_tr,←v.shift_eq hw,v.seed_shift]
  let k:= (Real.sqrt (det (v.F v.seed) v.M))⁻¹
  have hi:0<det (v.F v.seed) v.M:= hw.mark_index _
  have hk:0<k:= inv_pos.mpr (Real.sqrt_pos.mpr hi)
  let f:=k • (-v.F v.seed)
  have hn:v.pole v.a≠v.M:=by
    intro e
    have he:=congrArg Prod.snd e
    simp [Well.pole,Well.M] at he
    linarith only [he,h.right]
  have ht':tr f v.M=0:=by rw [smul_tr,ht,mul_zero]
  have hu:det f v.M=1:=by
    rw [smul_det,Node.neg_det];unfold k;rw [inv_pow,Real.sq_sqrt hi.le,inv_mul_cancel₀ hi.ne']
  have hv:(jac f v.M).1.2<0:=by
    unfold f;rw [Well.F,v.terms h.unit]
    simpa [jac,Well.M,Well.pole,Offset.Raw.make] using neg_neg_of_pos hk
  obtain ⟨P,hp⟩:=Convert.normalize ((TraceWall.origin_scale hk.ne').mpr hm)
    ((TraceWall.origin_scale hk.ne').mpr hs) ht' hu hv hn
  refine ⟨⟨P,k,_,hk,Convert.direct ht' (hu.symm ▸ zero_lt_one) hv hn,hp,?_⟩⟩
  ext <;>simp [Convert.columns,act]
end Chambers.Sct.Rich
