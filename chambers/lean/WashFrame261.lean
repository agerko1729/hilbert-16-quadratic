import WashBoth261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Wheel.Wash
open Chambers.Affine
variable {f g:Coeff} {K:Set Plane} {x:ℝ→Plane} {v p:Plane} {t a b:ℝ}
open FourCycles Confinement
variable {F:FourCycles.Field} {m:Plane} {y:ℝ}
variable {M:Matrix2} {H:Set Plane}
def moved (f:Coeff) (m:Plane) (M:Matrix2):=change M (-(act M m)) f
def recenter (f:Coeff) (m:Plane):=Perturb.coefficients ((field f).about m)
def circle (m:Plane) (H:Set Plane):=(fun z=>z-m) '' H
lemma place (hd:0<Affine.determinant M):Pushes M (-act M m) f (moved f m M):=change_spec M _ _ hd.ne'
lemma shift:Pushes Id2 (-m) f (recenter f m):=by
  apply Binest.push_vel (by norm_num [Id2,Affine.determinant,Affine.wedge])
  intro z
  rw [act_id,act_id,←field_eval]
  change ((field f).about m).eval (z+ -m)=vel f z
  rw [FourCycles.Field.eval_about,show m+(z+ -m)=z by abel,field_eval]
theorem center_vel (f:Coeff) (m z:Plane):vel (recenter f m) z=vel f (m+z):=by
  rw [←field_eval];exact (FourCycles.Field.eval_about ..).trans (field_eval ..)
theorem focus (h:m∈(field f).good):Node.Focus (jac f m):=by
  simpa [Node.Focus,trace_jac,determinant_jac,field_trace,field_det] using h.2
theorem rotor (h:m∈(field f).good) (hv:0<(jac f m).1.2):Rotor (recenter f m):=by
  exact rotor_push ((field_eval ..).symm.trans h.1) (focus h) shift (by rw [act_id,add_neg_cancel])
    (mul_pos (by norm_num [Id2,Affine.determinant,Affine.wedge]) hv)
theorem carry_circle (h:m∈(field f).good) (hv:0<(jac f m).1.2) (hd:0<Affine.determinant M)
    (hp:(field f).PeriodicOrbit H) (hs:Surrounds H m):
    Guard (moved f m M) (act M '' circle m H) ∧ RegularRim (moved f m M) (act M '' circle m H):=by
  let k:=place (m:=m) (f:=f) hd
  have hh:act M m+ -act M m=0:=add_neg_cancel _
  have ha:=rotor_push ((field_eval ..).symm.trans h.1) (focus h) k hh (mul_pos hd hv)
  have hb:0<det (moved f m M) 0:=by
    rw [←hh,(k.eigenvalues m).2,←field_det]
    exact good_det h
  have ht:=k.conjugacy.periodic hp
  have hu:=FourCycles.Conjugacy.surrounds_map k.conjugacy.map hs
  change Surrounds _ (act M m+ -act M m) at hu
  rw [hh] at hu
  have he:k.conjugacy.map '' H=act M '' circle m H:=by
    unfold circle;rw [image_image]
    congr 1;funext z
    change act M z+ -act M m=act M (z-m)
    rw [sub_eq_add_neg,act_add,act_neg]
  rw [he] at ht hu
  exact ⟨periodic_guard ha hb ht hu,RegularRim.of_orbit ht⟩
theorem guard (h:m∈(field f).good) (hv:0<(jac f m).1.2) (hp:(field f).PeriodicOrbit H) (hs:Surrounds H m):
    Guard (moved f m Id2) (circle m H):=by
  have hh:act Id2=id:=funext act_id
  simpa only [hh,image_id] using (carry_circle h hv (M:=Id2) (by norm_num [Id2,Affine.determinant,Affine.wedge]) hp hs).1
end Chambers.Wheel.Wash