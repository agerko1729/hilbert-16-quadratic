import AscendValeCore261
import AscendValeBud261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

open FourCycles.Confinement (Signed ZeroTrace LyapOrder)
open FourCycles.Confinement.Hopf (Half localNest)
open FourCycles.Focus.General (mode D4 D6 D8 F4 F6 F8 order)
open RootsChart
variable {a : Patch → Plane} {H : Signed (field (model p)) (vertex p)} {B : Half H}

namespace Germ
open FlatSheet (divided)

theorem positive (h : Mark p) (ha : Pin p (vertex p) a) (H : Signed (field (model p)) (vertex p)) :
    0<M (gap a H) (origin (code p)) := by
  let q := input a ∘ walk p
  have ho : q 0=(model p,vertex p) := by simp [q,walk_base h,input_base ha]
  have hd := (input_reg h.toArea.toIndex ha).differentiableAt
  rw [←walk_base h] at hd
  have hq : DifferentiableAt ℝ q 0 := hd.comp 0 (walk_d h)
  let T := fun t => Signed.timeOf H (Hopf.rad (q t))
  have hT : T 0=FourCycles.Confinement.turnTime (field (model p)) (vertex p) := by unfold T;rw [ho];exact Signed.time_base _
  have ht : DifferentiableAt ℝ T 0 := by
    have hb : DifferentiableAt ℝ (fun w => Hopf.rad (q w)) 0 :=
      ((Hopf.data_smooth.contDiffAt.analyticAt.differentiableAt.comp _ hq).prodMk (differentiableAt_const 0))
    have hp := (Signed.time_analytic H).differentiableAt
    rw [show FourCycles.Confinement.origin (field (model p)) (vertex p)=Hopf.rad (q 0) by rw [ho];rfl] at hp
    exact hp.comp (f:=fun w => Hopf.rad (q w)) 0 hb
  let V := fun t => (1+p.A+t)/(p.A+t)/2*T t
  have hp := h.toArea.pos
  have hv : DifferentiableAt ℝ V 0 := by unfold V;fun_prop (disch:=positivity)
  have hn : 0<V 0 := by unfold V;rw [hT];have := (point_trace h).Tpos;positivity
  have he : (fun t=>Signed.gap H (Hopf.rad (q t))) =ᶠ[𝓝 0] fun t => Real.exp (t*V t)-1 := by
    have hh := hq.continuousAt.tendsto;rw [ho] at hh
    filter_upwards [hh.eventually (Hopf.gap_zero H (point_trace h)),walk_spec h ha] with t ht hw
    have hz : vel (q t).1 (q t).2=0 := hw.1
    rw [(ht hz).2,show tr (q t).1 (q t).2 = _ from hw.2]
    unfold V T;congr 2;ring
  have hh : HasDerivAt (fun t=>Real.exp (t*V t)-1) (V 0) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).fun_mul hv.hasDerivAt).exp.sub_const 1)

  let g := fun t => gap a H ((code p,0),t)
  let d := fun t => -p.R (p.A+t)
  have hg : DifferentiableAt ℝ g 0 :=
    ((gap_reg h ha H 1).comp (f:=fun t:ℝ=>((code p,0),t)) 0
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  have hd : d 0 = 0 := by simp [d,h.flat]
  have hd' : HasDerivAt d (-FourCycles.Confinement.slope p p.A) 0 := by
    have hu := FourCycles.Confinement.slope_deriv p hp.ne'
    simpa [d,Function.comp_def] using (hu.comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_add p.A) (add_zero _).symm).fun_neg
  have hh' : g ∘ d = (fun t => Signed.gap H (Hopf.rad (q t))) := by
    funext t
    have hw : cap (code p) (d t)=walk p t := by
      change (angle p,p.A,p.e,ceiling p p.A p.e+(-p.R (p.A+t)))=_
      rw [h.ceiling,←sub_eq_add_neg];rfl
    change Signed.gap H (Hopf.rad (input a (cap (code p) (d t))))=_
    rw [hw];rfl
  have hj := hg.hasDerivAt.comp_of_eq 0 hd' hd.symm
  rw [hh'] at hj
  have hv' := hj.unique (hh.congr_of_eventuallyEq he)
  change 0<dslope g 0 0
  rw [dslope_same]
  exact pos_of_mul_pos_left (hv'.symm ▸ hn) (neg_pos.mpr h.toArea.end_slope).le


theorem base (h : Mark p) : cap (code p) 0=code p := coord_start h
theorem lift (h : Mark p) : Tendsto (fun v=>cap v 0) (𝓝 (code p)) (𝓝 (code p)) := by
  have he : ContinuousAt origin (code p) := by unfold origin;fun_prop
  have ht := (coord_reg h.toArea.toIndex).continuousAt.tendsto.comp he.tendsto
  rw [coord_start h] at ht
  exact ht

theorem jets (h : Mark p) (ha : Pin p (vertex p) a) (H : Signed (field (model p)) (vertex p))
    (h₅ : 5<Focused.strength p) (he : Hopf.first (model p) (vertex p)=0) :
    ∀ᶠ v in 𝓝 (code p), (∀ i<2, coeff i (fun r => gap a H ((v,r),0))=0) ∧
      W (gap a H) (v,0)=Shelf.grade (form (cap v 0))*small (form (cap v 0)) := by
  have ht := lift h
  have hv := (input_reg h.toArea.toIndex ha).continuousAt.tendsto
  rw [input_base ha] at hv
  have hs : Continuous (fun u : Patch => Focused.strength (form u)) := by
    change Continuous (fun u : Patch => (1+2*u.1.1)*(1+u.2.1));fun_prop
  filter_upwards [(hv.comp ht).eventually (Hopf.jet_form H),ht.eventually (bud_near h ha),
    ht.eventually (crest_near h he),ht.eventually (hs.continuousAt.eventually_mem (Ioi_mem_nhds h₅))]
    with v he hh hj h₅
  let z:=cap v 0
  let r:=form z
  let w:=anchor r
  obtain ⟨hu,hv⟩ := hh (cap_depth v 0)
  have hw : input a z=w := Prod.ext rfl hv
  simp only [Function.comp_apply,show input a (cap v 0)=w from hw] at he
  have h₀ : vel w.1 w.2=0 := (evalu _ _).symm.trans hu.zero
  let Q := mode (field w.1) w.2
  have hc (i : ℕ) : coeff i (fun r => gap a H ((v,r),0))=Hopf.jet H w i := by
    rw [←hw];rfl
  rw [W_coeff,hc]
  by_cases hd : D4 Q=0
  · have hg := hu.base_jet hd
    have hk := hj ⟨cap_depth v 0,hg.ge,h₅.le⟩
    have hs := he _ _ _ (F6 Q hd) (hk.second ((grade_eq_zero hk).mp hg) h₅).ne h₀ hu.trace'
    constructor
    · intro i hi
      rw [hc,hs i (by omega),zero_pow (by omega),zero_mul]
    rw [hs 2 (by decide),zero_pow (by decide),zero_mul,hg,zero_mul]
  have hs := he _ _ _ (F4 Q) hd h₀ hu.trace'
  constructor
  · intro i hi
    rw [hc,hs i (by omega),zero_pow (by omega),zero_mul]
  have ht := hu.first
  rw [←hu.grade,Hopf.first] at ht
  rw [hs 2 (by decide)]
  change (0:ℝ)^0*(Hopf.pref (anchor r) 2*D4 (mode (field (model r)) (vertex r)))=Shelf.grade r*small r
  unfold small
  have hpos : 0<omega r := hu.freq_pos
  field_simp
  linear_combination (Hopf.pref (anchor r) 2)*ht

end Germ

end Chambers.Ascend.Basin.Vale
