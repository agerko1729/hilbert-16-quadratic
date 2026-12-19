import CorkFrame261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet.Bowing
variable {a:Sheet} {r d e:ℝ}
def carry (a:Sheet) (r:ℝ) (p:Plane):=act (model a r) p+loc a
def rear (a:Sheet) (r d e:ℝ):=change (inv (model a r)) (-act (inv (model a r)) (loc a)) (seek a r d e)
theorem model_det (hr:a.u<r):determinant (model a r)≠0:=by
  simp [determinant,model,wedge];linarith only [hr]
theorem push (hr:a.u<r) (d e:ℝ):Pushes (model a r) (loc a) (rear a r d e) (seek a r d e):=by
  apply Binest.push_vel (model_det hr);intro p
  have hp:Pushes (inv (model a r)) (-act (inv (model a r)) (loc a)) (seek a r d e) (rear a r d e):=change_spec _ _ _ (inv_nondegenerate _ (model_det hr))
  have he:=hp.forward (act (model a r) p+loc a)
  rw [act_add,inv_act _ _ (model_det hr),add_neg_cancel_right] at he
  rw [he,act_inv _ _ (model_det hr)]
theorem carried (h:a.Side) (r:ℝ) (p:Plane):sc a (carry a r p)=(a.u-r)*p.2:=by
  have hm:=chord h
  unfold sc at hm
  simp [carry,act,model,sc]
  linear_combination hm
theorem lined (a:Sheet) (r:ℝ) (p:Plane):bar a (carry a r p)=height a+(m a-a.u)*p.1-(r-m a)*p.2:=by
  simp [height,bar,carry,act,model];ring
theorem motion (h:a.Side) (hr:a.u<r) (d e:ℝ) (p:Plane):(vel (rear a r d e) p).1=
    -a.q*p.2*(bar a (carry a r p)-n a):=by
  have hu:=axes a r d e (carry a r p)
  rw [carried h,show vel _ (carry a r p)=_ from (push hr d e).forward p] at hu
  simp only [act,model] at hu
  apply mul_left_cancel₀ (sub_pos.mpr hr).ne'
  linear_combination hu
theorem vertical (hr:a.u<r) (d e:ℝ) (p:Plane):(vel (rear a r d e) p).2= -(vel (rear a r d e) p).1-(vel (seek a r d e) (carry a r p)).2:=by
  rw [show vel _ (carry a r p)=_ from (push hr d e).forward p]
  simp only [act,model];ring
theorem diagonal (hr:a.u<r) (d e:ℝ):
    tr (rear a r d e) 0=tr (seek a r d e) (loc a) ∧ det (rear a r d e) 0=det (seek a r d e) (loc a):=by
  obtain ⟨ht,hd⟩:=(push hr d e).eigenvalues 0
  simp only [act_zero,zero_add] at ht hd;exact ⟨ht.symm,hd.symm⟩
theorem inj {D:Matrix2} {v:Plane} (M:Pushes D v f g):Injective (act D):=by
  intro a b he
  have hh:=congrArg (act (inv D)) he
  rwa [inv_act _ _ M.nonsingular,inv_act _ _ M.nonsingular] at hh
theorem centerR (h:a.Side) (hr:a.u<r) (d e:ℝ):vel (rear a r d e) 0=0:=by
  apply inj (push hr d e)
  rw [act_zero,←(push hr d e).forward,act_zero,zero_add,zero r d e h]
theorem opposite (h:a.Side) (hr:a.u<r) (d e:ℝ):Node.Focus (jac (rear a r d e) 0)→Rotor (rear a r d e):=by
  intro hv
  have ht (x:ℝ):(vel (rear a r d e) (0,x)).1= -a.q*x*(height a-(r-m a)*x-n a):=by
    rw [motion h hr,lined];simp
  have he:0< -(jac (rear a r d e) 0).2.1:=by
    have hu:=ht 1;have hw:=ht (-1)
    simp [jac,vel,hom] at hu hw ⊢
    linarith only [hu,hw,mul_pos h.good.1.1 (limit h)]
  have hi:=hv.sign (show ((0,1):Plane)≠0 by simp)
  simp only [wedge,act,zero_mul,mul_zero,zero_add,mul_one,one_mul,zero_sub] at hi
  exact ⟨centerR h hr d e,fun _ hn=>pos_of_mul_pos_right (hv.sign hn) (pos_of_mul_pos_left hi he.le).le⟩
theorem guard_axis (h:a.Side) (hr:a.u<r) (d e:ℝ) (he:vel (rear a r d e) p=0) (hy:p.2=0):0≤det (rear a r d e) p:=by
  have hu:=push hr d e
  have hp:vel (seek a r d e) (carry a r p)=0:=by rw [carry,hu.forward,he,act_zero]
  rw [←(hu.eigenvalues _).2]
  change 0≤det (seek a r d e) (carry a r p)
  rcases two r d e h hp (by rw [carried h,hy,mul_zero]) with hi|hi <;>rw [hi]
  · rw [(center a r d e).2.1];exact h.good.pos.le
  exact (live r d e h).le
end Sheet.Bowing
end Chambers.Sct.Inlet
