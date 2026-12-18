import CrowdClock261

/-! The direct secant frame for a pair of positive marks,
normalizing a clockwise weak mark. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
variable {f g : Coeff} {m n : Plane}

theorem extract (hz : vel g 0=0) (hp : vel g (1,0)=0)
    (h : act (jac g 0) (1,0)=(0,-1)) (ht : tr g 0=0) (hd : det g 0=1) :
    ∃a b c, g=Double.secant a b c (tr g (1,0)) := by
  simp [vel,hom,Prod.ext_iff] at hz hp
  simp [act,jac,Prod.ext_iff] at h
  simp [tr,h.1] at ht
  simp [det,h.1,h.2] at hd
  refine ⟨-g 4,g 5,g 11,?_⟩
  ext i;fin_cases i <;> simp [Double.secant,tr] <;> linarith

def columns (f : Coeff) (m n : Plane) : Matrix2 := (n-m,-act (jac f m) (n-m))

theorem direct (ht : tr f m=0) (hd : 0<det f m) (hy : (jac f m).1.2<0) (hn : n≠m) :
    0<determinant (columns f m n) := by
  have hv : Node.Focus (jac f m) := by rw [Node.Focus,trace_jac,determinant_jac,ht];linarith
  have hh := neg_of_mul_pos_right (hv.sign (sub_ne_zero.mpr hn)) hy.le
  have he : determinant (columns f m n)= -wedge (n-m) (act (jac f m) (n-m)) := by
    simp [columns,determinant,wedge];ring
  rw [he,neg_pos];exact hh

theorem normalize (hz : vel f m=0) (hp : vel f n=0) (ht : tr f m=0) (hd : det f m=1)
    (hy : (jac f m).1.2<0) (hn : n≠m) :
    ∃a b c,Pushes (columns f m n) m (Double.secant a b c (tr f n)) f := by
  let A := columns f m n
  have hA := (direct ht (hd.symm ▸ zero_lt_one) hy hn).ne'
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
  have hc : act M (act (jac f m) (n-m))=(0,-1) := by
    rw [show act (jac f m) (n-m)=act A (0,-1) by simp [act,A,columns]]
    exact inv_act _ _ hA
  have he := congrArg (fun B => act B (n-m)) (k.derivative m)
  simp only [hx,act_comp,ha,hc] at he
  have hi := k.eigenvalues m
  rw [hx,ht,hd] at hi
  obtain ⟨a,b,c,eq⟩ := extract (by simpa only [hx,hz,act_zero] using k.forward m) (by rw [←hb,k.forward,hp,act_zero]) he hi.1 hi.2
  rw [←hb,(k.eigenvalues n).1] at eq
  exact ⟨a,b,c,eq ▸ k'⟩
end Chambers.Fence.Crowd
