import HingePersist261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
variable {c:ℝ}
def Enough (f:Coeff) (m:Plane):=∀ᶠq in 𝓝 (f,m),vel q.1 q.2=0→2≤(sizes q.1 q.2).2
theorem Enough.me (h:Enough f m) (hm:vel f m=0):2≤(sizes f m).2:=(mem_of_mem_nhds h) hm
theorem Enough.near (h:Enough f m):∀ᶠq in 𝓝 (f,m),Enough q.1 q.2:=eventually_eventually_nhds.mpr h
theorem enough (h:f∈U) (hm:vel f m=0) (hn:2≤(sizes f m).2):Enough f m:=by
  filter_upwards [Capture.mark_constant h hm] with q hq he;rw [hq he];exact hn
theorem Enough.pull (h:Pushes M u f g) (he:Enough g (act M m+u)):Enough f m:=by
  have hc:Continuous (fun q:Coeff×Plane=>(change M u q.1,act M q.2+u)):=by
    refine (change_cont continuous_const continuous_const continuous_fst (fun _=>h.nonsingular)).prodMk ?_
    unfold act;fun_prop
  rw [h.unique (change_spec M u f h.nonsingular)] at he
  filter_upwards [(hc.tendsto (f,m)).eventually he] with q hq hn
  have hk:=change_spec M u q.1 h.nonsingular
  rw [hk.sizes_eq q.2]
  exact hq (zero_push hk hn)
theorem Enough.push (he:Enough f m) (h:Pushes M u f g):Enough g (act M m+u):=by
  apply pull h.inverse
  rw [act_add,inv_act _ _ h.nonsingular,add_neg_cancel_right]
  exact he
theorem spin_smul (c:ℝ) (f:Coeff) (z w:Plane):spin (c • f) z w=c*spin f z w:=by
  simp [spin,wedge,jac,act];ring
theorem Enough.scaled (he:Enough f m) (hc:c≠0):Enough (c • f) m:=by
  have h:Continuous (fun q:Coeff×Plane=>(c⁻¹ • q.1,q.2)):=by fun_prop
  have hh:Enough (c⁻¹ • c • f) m:=by rwa [inv_smul_smul₀ hc]
  filter_upwards [(h.tendsto (c • f,m)).eventually hh] with q hq hn
  rw [sizes_scale (inv_ne_zero hc)]
  apply hq
  change hom (c⁻¹ • q.1) q.2 1=0
  rw [smul_hom,show hom q.1 q.2 1=0 from hn,smul_zero]
theorem Aligned.twist (ha:Aligned f z) (h:Pushes M u (c • f) g) (hd:0<determinant M*c):
    Aligned g (act M z+u):=by
  intro v hn hv
  rw [←act_inv M v h.nonsingular] at hn hv ⊢
  rw [spin_push h,spin_smul,←mul_assoc];rw [h.angular,smul_ang,←mul_assoc] at hv
  exact mul_pos hd (ha _ (fun he=>hn (by rw [he,act_zero])) ((mul_eq_zero.mp hv).resolve_left hd.ne'))
theorem Aligned.height (ha:Aligned p.make z):0<z.2:=by
  simpa [spin,wedge,act,jac,Raw.make] using ha (1,0) (by simp) (by simp [ang,hom,Raw.make])

end Chambers.Hinge
