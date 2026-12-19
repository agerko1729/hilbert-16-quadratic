import PorticoDivision261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
variable {Z:Plane→ℝ} {V:Plane→Plane} {d:Coeff}
lemma affine_start (p q:Plane):HasDerivAt (fun t:ℝ=>p+t • q) q 0:=by
  have h:=((hasDerivAt_id' (0:ℝ)).smul_const q).const_add p
  rw [one_smul] at h;exact h
lemma directional {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W:Plane→E} (h:DifferentiableAt ℝ W p) (q:Plane):
    HasDerivAt (fun t:ℝ=>W (p+t • q)) (fderiv ℝ W p q) 0:=
  h.hasFDerivAt.comp_hasDerivAt_of_eq 0 (affine_start p q) (by simp)
lemma parameter (f:Coeff) (p q:Plane) (t:ℝ):vel f (p+t • q)=vel f p+t • (act (jac f p) q+t • hom f q 0):=by
  ext <;> simp [jac,act,vel,hom] <;> ring
lemma local_speed (f:Coeff) (p q:Plane):HasDerivAt (fun t:ℝ=>vel f (p+t • q)) (act (jac f p) q) 0:=by
  simp_rw [parameter]
  have hv:=((hasDerivAt_id' (0:ℝ)).smul (affine_start (act (jac f p) q) (hom f q 0))).const_add (vel f p)
  apply hv.congr_deriv;simp
def flux (f d:Coeff) (Z:Plane→ℝ) (p:Plane):=
  wedge (vel d p) (vel f p)+tr f p*Z p-fderiv ℝ Z p (vel f p)
theorem bridge (h:ContDiff ℝ 1 V) (hz:ContDiff ℝ 1 Z) (hg:∀ᶠq in 𝓝 p,wedge (V q) (vel f q)=Z q):
    wedge (force f d V p) (vel f p)=flux f d Z p:=by
  have hj:Z p=wedge (V p) (vel f p):=(mem_of_mem_nhds hg).symm
  let z:=vel f p
  have ht:Tendsto (fun t:ℝ=>p+t • z) (𝓝 0) (𝓝 p):=by simpa only [zero_smul,add_zero] using (affine_start p z).continuousAt.tendsto
  have hu:=directional (hz.differentiable one_ne_zero p) z
  have hd:=wedge_d (directional (h.differentiable one_ne_zero p) z) (local_speed f p z)
  have he:=hu.unique (hd.congr_of_eventuallyEq ((ht.eventually hg).mono fun _ h=>h.symm))
  simp only [zero_smul,add_zero,z] at he
  unfold flux force drag
  rw [he,hj]
  simp [wedge,jac,act,tr];ring
lemma drag_cont (h:ContDiff ℝ 1 V):Continuous (drag f V):=by
  have hs:=h.continuous
  have hu:=h.continuous_fderiv one_ne_zero
  unfold drag jac act vel hom;fun_prop
lemma force_cont (h:ContDiff ℝ 1 V):Continuous (force f d V):=(vel_D d).continuous.add (drag_cont h)
lemma lead_det (f:Coeff) (p:Plane):determinant (jac f p)=det f p:=by simp [determinant,wedge,jac,det];ring
theorem still {u:Plane→Plane} (h:ContinuousAt u p) (he:vel f p=0) (hd:det f p≠0)
    (ht:∀ᶠq in 𝓝 p,0≤wedge (u q) (vel f q)):u p=0:=by
  by_contra hn
  let q:=act (inv (jac f p)) (-perp (u p))
  have hq:act (jac f p) q= -perp (u p):=act_inv _ _ ((lead_det f p).trans_ne hd)
  let a:=fun t:ℝ=>p+t • q
  have ha:Tendsto a (𝓝 0) (𝓝 p):=by simpa only [zero_smul,add_zero] using (affine_start p q).continuousAt.tendsto
  let b:=fun t:ℝ=>wedge (u (a t)) (-perp (u p)+t • hom f q 0)
  have hc:ContinuousAt b 0:=by
    have hu:ContinuousAt (u ∘ a) 0:=by simpa [ContinuousAt,a] using h.tendsto.comp ha
    have hj:ContinuousAt (fun t:ℝ=> -perp (u p)+t • hom f q 0) 0:=by fun_prop
    exact (hu.fst.mul hj.snd).sub (hu.snd.mul hj.fst)
  have hb:b 0<0:=by
    have hs:=sq_pos hn
    simp [b,a,perp,wedge,Affine.sq] at *;nlinarith only [hs]
  obtain ⟨t,ht,hu,hv⟩:=((eventually_mem_nhdsWithin (s:=Ioi (0:ℝ))).and
    (((ha.eventually ht).and (hc.eventually_lt_const hb)).filter_mono nhdsWithin_le_nhds)).exists
  unfold a at hu;rw [parameter,he,zero_add,hq,wedge_scale₂] at hu
  exact hu.not_gt (mul_neg_of_pos_of_neg ht hv)
end Chambers.Portico
