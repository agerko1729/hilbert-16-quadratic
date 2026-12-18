import SctExpel261
import SctPrepare261
import SecLarger261
import SecForward261

/-! A trapped repelling weak focus forces two cycles after
    every sufficiently small negative radial detuning. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct
open Wheel Chambers.Affine
open Node.Elliptic (Sole Trap key)
variable {f g : Coeff} {A : Matrix2}

theorem two_birth (h : Trap f) (hr : Rotor f) (hl : LeadingRegular f) (hs : SimpleZeros f)
    (hv : 0<det f 0) (ht : tr f 0=0) (hf : 0<Hopf.first f 0) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ¬noPair (bias f (-d)) := by
  obtain ⟨g,K,hg,he,hp⟩ := h
  have hh := nearby hl hs hv
  have ha := weak_birth hr.base ht hv (t:= -2) (by linarith only [hf])
    ((inner_open hg.finiteSize.isClosed).mem_nhds hg.origin)
  filter_upwards [self_mem_nhdsWithin,ha,(bias_limit f (-2)).eventually hh,
    (bias_limit f (-1)).eventually (hh.and ((he.near hg).and (hp.near hg hr)))]
    with d hd ha hh he hu
  change 0<d at hd
  rw [neg_one_mul] at he
  obtain ⟨H,hH,hI⟩ := ha
  have b := periodic_guard (hr.biased (-2*d)) hh.2 hH.1.1.1 hH.1.2.2
  have e : bias (bias f (-2*d)) d = bias f (-d) := by rw [bias_add,show -2*d+d= -d by ring]
  have hv : tr (bias f (-d)) 0<0 := by rw [bias_tr,ht];linarith only [hd]
  have hb := b.inner_orbit hd
  rw [e] at hb
  obtain ⟨G,hG,hG',hs⟩ := hb hv he.1.2 he.1.1
  obtain ⟨r,_,hp⟩ := b.point (show ((1,0):Plane)≠0 by simp)
  have hx := (RegularRim.of_orbit hH.1.1.1).strict b (Guard.rim_closure hp) (b.nonzero hp.1)
  rw [bias_spin,←bias_spin f (-d)] at hx
  have ho : Out (bias f (-d)) (bias f (-2*d)) H :=
    fun p _ => ⟨d,hd,by rw [←e,bias_vel]⟩
  obtain ⟨J,hJ,_,hJ',hs'⟩ := hg.forward_shell (hr.biased _) b he.2.1 (he.2.2 (hr.biased _).base)
    (ho.exits b) he.1.1 (hI hp.1) (fun h => inner_ne h hp.1) hx
  rw [←hu ⟨hG,hs⟩ ⟨hJ,hs'⟩] at hJ'
  obtain ⟨_,_,_,_,rfl⟩ := hG
  exact hJ' (mem_range_self 0) (hG' (mem_range_self 0))

theorem Face.high (h : Sct.Face f) (hk : 0<f 10) (hv : f 10<2*f 3) :
    1/2≤(project f).q := by
  have he := congrArg Prod.fst (h.pushes.boundary (1,0))
  simp [Chart.shear,act,hom,h.level] at he
  have ht : (project f).q*f 10=f 3 := by
    change Chart.process f 3*f 10=f 3
    apply mul_left_cancel₀ h.mixed
    linear_combination he
  apply le_of_mul_le_mul_right _ hk
  linarith only [ht,hv]

theorem forbidden (h : Pushes A 0 f g) (hc : Sct.Face g) (hu : key g≠0)
    (hk : 0<g 10) (hv : g 10<2*g 3) (hs : Sole f) (ht : tr f 0<0) : noPair f := by
  have hp := h.comp hc.pushes
  rw [act_zero,zero_add,←Perturb.coefficients_field (Chart.process g),hc.spec] at hp
  obtain ⟨hz,he⟩ := center hp hs.1
  have hb := hc.tilt hu
  have hh := hc.positive.expels ((lt_or_gt_of_ne hb).imp_right fun h => ⟨h,hc.high hk hv⟩)
    hz hc.height (he.trans_lt ht)
  have hn : Tests.Narrow (field f) 0 := by
    apply Tests.Narrow.unpush hp;rw [act_zero,zero_add,Perturb.field_coefficients]
    exact hh.subsingle hc.height
  have hg : Tests.Clean (field f) 0 := by
    apply Tests.Clean.unpush hp;rw [act_zero,zero_add,Perturb.field_coefficients]
    exact hh.clean
  have hn' := hg.no_neutral hs.surrounds
  have hz := (field_eval _ _).trans hs.1
  exact fun _ hG _ hH => hn ⟨Return.orbit_isolated hn' hG.1,hz,hG.2⟩ ⟨Return.orbit_isolated hn' hH.1,hz,hH.2⟩

theorem push_bias (h : Pushes A 0 f g) (t : ℝ) : Pushes A 0 (bias f t) (bias g t) := by
  apply Binest.push_vel h.nonsingular
  intro p
  rw [bias_vel,bias_vel,act_add,act_scale,h.forward,add_zero]

theorem blocked (h : Pushes A 0 f g) (hc : Sct.Face g) (hu : key g≠0)
    (hk : 0<g 10) (hv : g 10<2*g 3) (hs : Sole f) (ht : tr f 0=0)
    (hl : LeadingRegular f) (hr : Rotor f) (hb : Trap f) (hf : 0<Hopf.first f 0) : False := by
  obtain ⟨d,hd,hs',hc',hn⟩ := (eventually_mem_nhdsWithin.and
    (((bias_limit f (-1)).eventually (hs.near hl)).and (((bias_limit g (-1)).eventually hc.near).and
    (two_birth hb hr hl hs.simple hs.2.1 ht hf)))).exists
  rw [neg_one_mul] at hs' hc'
  apply hn
  apply forbidden (push_bias h (-d)) (hc' hc.level) hu hk hv (hs' (hr.biased _).base)
  rw [bias_tr,ht];linarith only [show 0<d from hd]

end Chambers.Sct
