import BautinChart261

/-! Continuity in both directions of the Bautin coordinates. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Bautin
open Chambers.Affine
open FourCycles.Confinement (freq)
open FourCycles.Focus.General (Quad wave R K poly frame back original)
variable {S : Set Plane}

theorem domain_cont : ContinuousOn chart (domain S) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let a := fun z : domain S => z.val.1
  let x := fun z : domain S => z.val.2.1
  let r := fun z : domain S => z.val.2.2.1
  let k := fun z : domain S => z.val.2.2.2.1
  let w := fun z : domain S => z.val.2.2.2.2.1
  let p := fun z : domain S => z.val.2.2.2.2.2
  have ha : Continuous a := continuous_subtype_val.fst
  have hx : Continuous x := continuous_subtype_val.snd.fst
  have hr : Continuous r := continuous_subtype_val.snd.snd.fst
  have hk : Continuous k := continuous_subtype_val.snd.snd.snd.fst
  have hw : Continuous w := continuous_subtype_val.snd.snd.snd.snd.fst
  have hp : Continuous p := continuous_subtype_val.snd.snd.snd.snd.snd
  have hn (z : domain S) : determinant (mat (r z) (k z)) ≠ 0 :=
    (mat_det _ _).trans_ne (show k z < 0 from z.property.2.2.2.1).ne
  have hN (z : domain S) : Affine.sq (x z) ≠ 0 := (sq_pos z.property.2.1).ne'
  have hm : Continuous (fun z => inv (mat (r z) (k z))) := by
    have h₁ : Continuous (fun z => determinant (mat (r z) (k z))) := by simp [mat_det,hk]
    have h₂ : Continuous (fun z => adj (mat (r z) (k z))) := by unfold adj mat; fun_prop
    exact (h₁.inv₀ hn).smul h₂
  have hu : Continuous (fun z => u (a z) (x z)) := by
    apply Continuous.div _ _ hN
    · unfold m n; fun_prop
    unfold Affine.sq; fun_prop
  have hv : Continuous (fun z => v (a z) (x z)) := by
    apply Continuous.div _ _ hN
    · unfold m n; fun_prop
    unfold Affine.sq; fun_prop
  have hd : Continuous (fun z => core (w z) (mode (a z) (x z))) := by
    apply continuous_pi
    intro j; fin_cases j <;> simp [core,mode,FourCycles.Focus.General.slice] <;> fun_prop
  exact (change_cont hm hp hd (fun z => inv_nondegenerate _ (hn z))).prodMk hp

theorem data_cont : ContinuousOn data Weak := by
  rw [continuousOn_iff_continuous_domRestrict]
  let f := fun z : Weak => z.val.1
  let p := fun z : Weak => z.val.2
  let C := fun z : Weak => osc (f z) (p z)
  have hf : Continuous f := continuous_subtype_val.fst
  have hp : Continuous p := continuous_subtype_val.snd
  have hfr : Continuous (fun z => freq (field (f z)) (p z)) := by
    simp only [freq,field_det]
    unfold det; fun_prop
  have hx : Continuous (fun z => (field (f z)).X.dx (p z)) := by simp [field,FourCycles.Poly.dx]; fun_prop
  have hy : Continuous (fun z => (field (f z)).Y.dx (p z)) := by simp [field,FourCycles.Poly.dx]; fun_prop
  have hn (z : Weak) : (field (f z)).Y.dx (p z) ≠ 0 :=
    (Hopf.zeroTrace z.property.2.1 z.property.2.2.1).ynz
  have hr : Continuous (fun z => R (field (f z)) (p z)) := hx.neg.div hy hn
  have hk : Continuous (fun z => K (field (f z)) (p z)) := hfr.div hy hn
  have hK (z : Weak) : K (field (f z)) (p z) ≠ 0 :=
    (show K (field (f z)) (p z) < 0 from (data_chart z.property).1.2.2.2.1).ne
  have hback (q : Plane) : Continuous (fun z => back (field (f z)) (p z) q) := by
    unfold back; fun_prop (disch := exact hK)
  have hpoly (q : Plane) : Continuous (fun z => poly (field (f z)) (p z) q) := by
    have hv : Continuous (fun z => wave (original (field (f z))) (back (field (f z)) (p z) q)) := by
      simp only [←quad_spec,Sense.Q,hom]
      fun_prop
    unfold poly frame; fun_prop
  have hax : Continuous (fun z => axis (C z)) := by
    simp only [axis,C,osc,FourCycles.Focus.General.mode]; fun_prop
  have ha₃ : Continuous (fun z => a3 (C z)) := by
    simp only [a3,C,osc,FourCycles.Focus.General.mode]; fun_prop
  have hb₃ : Continuous (fun z => b3 (C z)) := by
    simp only [b3,C,osc,FourCycles.Focus.General.mode]; fun_prop
  have hd : Continuous (fun z => 4*Affine.sq (axis (C z))^2) :=
    continuous_const.mul (((hax.fst.pow 2).add (hax.snd.pow 2)).pow 2)
  have hne (z : Weak) : 4*Affine.sq (axis (C z))^2 ≠ 0 := by
    have hm : axis (C z) ≠ 0 := (data_chart z.property).1.2.1
    have hh := sq_pos hm
    positivity
  have hc : Continuous (fun z => tag (C z)) := by
    have hm := (show Continuous m by unfold m; fun_prop).comp hax
    have hn' := (show Continuous n by unfold n; fun_prop).comp hax
    exact (continuous_const.add (((ha₃.mul hm).sub (hb₃.mul hn')).div hd hne)).prodMk
      (((ha₃.mul hn').add (hb₃.mul hm)).neg.div hd hne)
  exact hc.prodMk (hax.prodMk (hr.prodMk (hk.prodMk (hfr.prodMk hp))))

def homeomorph : domain BautinBands.canonical ≃ₜ Weak where
  toFun x := ⟨_,(chart_data x.property).1⟩
  invFun x := ⟨_,(data_chart x.property).1⟩
  left_inv x := Subtype.ext (chart_data x.property).2
  right_inv x := Subtype.ext (data_chart x.property).2
  continuous_toFun := domain_cont.domRestrict.subtype_mk _
  continuous_invFun := data_cont.domRestrict.subtype_mk _

end Chambers.Bautin
