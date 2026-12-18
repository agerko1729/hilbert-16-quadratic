import SctReverse261
import AscendPositiveRatio261

/-! A single upper return in the signed sink chart expands
    unless the low-index residue bounds hold. The exceptional
    obstruction is computed before processing the chart. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct
open Chambers.Affine
open Node.Elliptic (Sole key)
open FourCycles (Params)
open Bridge (dual larger)
variable {f : Coeff} {c : RChart} {m : Plane} {p : Params}

theorem reverse_larger (f : Coeff) : larger (reverse f)= -larger f := by
  simp [larger,reverse,reflect];ring
theorem reverse_dual (f : Coeff) : dual (reverse f)= -dual f := by
  rw [dual,reverse_key,reverse_larger,dual,mul_neg]

def mixed (f : Coeff) := f 4*f 10+f 11*(f 10-2*f 3)

theorem Face.coefs (h : Face f) :
    (project f).q=f 3/f 10 ∧ (project f).B=Sct.mixed f/(f 10)^2 ∧
    (project f).C=(f 3*(f 11)^2-f 4*f 11*f 10+f 5*(f 10)^2)/(f 10)^3 := by
  let g := Chart.process f
  have hp := h.pushes
  have hq : g 3*f 10=f 3 := by
    apply mul_left_cancel₀ h.mixed
    have he := congrArg Prod.fst (hp.boundary (1,0))
    simp [Chart.shear,act,hom,h.level] at he
    linear_combination he
  have hb : g 4*(f 10)^2=f 4*f 10+f 11*(f 10-2*f 3) := by
    have he := congrArg Prod.fst (hp.boundary (1,1))
    have hk := congrArg Prod.fst (hp.boundary (-1,1))
    simp [Chart.shear,act,hom,h.level] at he hk
    linear_combination (he-hk)/2-2*f 11*hq
  have hw : g 5*(f 10)^3=f 3*(f 11)^2-f 4*f 11*f 10+f 5*(f 10)^2 := by
    apply mul_left_cancel₀ h.mixed
    have he := congrArg Prod.fst (hp.boundary (-f 11,f 10))
    simp [Chart.shear,act,hom,h.level] at he
    linear_combination he
  exact ⟨(eq_div_iff h.mixed).mpr hq,(eq_div_iff (pow_ne_zero _ h.mixed)).mpr hb,
    (eq_div_iff (pow_ne_zero _ h.mixed)).mpr hw⟩

theorem Face.nonexcept (h : Face f) (hn : larger f≠0) (w : (project f).Roots)
    (hq : w.params.q<1/2) : w.params.nonexceptional := by
  let c := project f
  have hb : c.B≠0 := w.B_ne
  have h₁ : 1-2*c.q≠0 := by change c.q<1/2 at hq;linarith only [hq]
  have he : c.C*(1-2*c.q)^2-c.q*c.B^2=larger f/(f 10)^3 := by
    unfold c
    rw [h.coefs.1,h.coefs.2.1,h.coefs.2.2]
    unfold Sct.mixed larger
    field_simp [h.mixed];ring
  intro hh
  change c.C/c.B^2=c.q/(1-2*c.q)^2 at hh
  have hh := (div_eq_div_iff (pow_ne_zero _ hb) (pow_ne_zero _ h₁)).mp hh
  exact div_ne_zero hn (pow_ne_zero _ h.mixed) (he.symm.trans (sub_eq_zero.mpr hh))

def deep (p : Params) := p.admissible ∧ (1+p.A)*125*p.k*p.θ/32 < p.β
def shallow (f : Coeff) := 0<(project f).B → ∀ w : (project f).Roots, ¬deep w.params

theorem shallow_expels (h : p.indefinite) (he : p.q<1/2 → p.nonexceptional) (hb : ¬deep p)
    (hv : p.field.eval m=0) (hy : 0<m.2) (ht : p.field.trace m<0) : Expels p.field m := by
  intro G hs P x hr
  by_contra! hn
  have hG := Ascend.strong_orbit hr.1 hv (FourCycles.Saddle.chart p).hor_T ht.ne hs
  have hm : m∈p.field.marks := ⟨G,hG⟩
  exact hb (ChamberInputs.indefinite_sink h (fun _ h _ => he h)
    ⟨(FourCycles.disk_marks p.field).subset_good hm,ht⟩ hy hG hr hn)

theorem Face.repels (h : Face f) (hn : dual f≠0) (hb : shallow f)
    (hv : (project f).field.eval m=0) (hy : 0<m.2) (ht : (project f).field.trace m<0) :
    Expels (project f).field m := by
  rcases lt_or_gt_of_ne (h.tilt (left_ne_zero_of_mul hn)) with hc|hc
  · exact h.positive.expels (.inl hc) hv hy ht
  obtain ⟨w⟩ := h.positive.pos_roots hc
  have hdiff : ContDiff ℝ 3 w.change.map := by
    change ContDiff ℝ 3 (fun z : Plane => w.matrix.apply z+0)
    unfold FourCycles.Perko.Mat.apply;fun_prop
  have hs : 0<w.change.scale := inv_pos.mpr (mul_pos hc w.hs)
  apply Expels.pull w.change hs hdiff
  apply shallow_expels (h.positive.indefinite w) (h.nonexcept (right_ne_zero_of_mul hn) w) (hb hc w)
    (w.change.equilibrium hv) (Tests.Roots.mot w hy)
  rw [Tests.Roots.scalar];exact mul_neg_of_pos_of_neg hs ht

theorem Face.thin (h : Face f) (hb : shallow f) (hn : dual f≠0) (hs : Sole f) (ht : tr f 0<0) :
    ¬neutral f ∧ Wheel.noPair f := by
  have hp := h.pushes
  rw [←Perturb.coefficients_field (Chart.process f),h.spec] at hp
  obtain ⟨hz,he⟩ := center hp hs.1
  have hh := h.repels hn hb hz h.height (he.trans_lt ht)
  have hn : Tests.Narrow (field f) 0 := by
    apply Tests.Narrow.unpush hp;rw [act_zero,zero_add,Perturb.field_coefficients]
    exact hh.subsingle h.height
  have hg : Tests.Clean (field f) 0 := by
    apply Tests.Clean.unpush hp;rw [act_zero,zero_add,Perturb.field_coefficients]
    exact hh.clean
  have hn' := hg.no_neutral hs.surrounds
  have hz := (field_eval _ _).trans hs.1
  exact ⟨hn',fun _ hG _ hH => hn ⟨Return.orbit_isolated hn' hG.1,hz,hG.2⟩ ⟨Return.orbit_isolated hn' hH.1,hz,hH.2⟩⟩

end Chambers.Sct
