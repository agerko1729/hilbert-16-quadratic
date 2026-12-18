import AscendFlatPhys261

/-! The quadratic jet of the normalized return on the
trace sheet and its strict forcing derivative. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.FlatSheet.Mark
open FourCycles (Params)
open FourCycles.Confinement (Signed)
open FourCycles.Focus.General (D4 mode F4 F6)
open Bautin (model)
open RootsChart (coeff)
variable {p : Params} (a : Mark p) (H : Signed (field (model p)) (vertex p))

theorem jet_weak (h₅ : Focused.strength p<5) :
    ∀ᶠ v in 𝓝 (axis p), (∀ i<2, coeff i (fun r => a.gap H ((v,r),0))=0) ∧
      W (a.gap H) (v,0)=Chambers.Hopf.pref (model (sheet p v),vertex (sheet p v)) 2 *
        (Chambers.Hopf.first (model (sheet p v)) (vertex (sheet p v))/8) := by
  have hc : ContinuousAt origin (axis p) := by unfold origin;fun_prop
  have he := (a.site_tends.comp hc.tendsto).eventually (Chambers.Hopf.jet_form H)
  have ht : Continuous (fun v : Plane => Focused.strength (sheet p v)) := by
    change Continuous (fun v : Plane => (1+2*p.q)*(1+v.1))
    fun_prop
  filter_upwards [he,a.sheet_mark,ht.continuousAt.eventually_mem (Iio_mem_nhds h₅)]
    with v he hh h₅
  let r := sheet p v
  let w := (model r,vertex r)
  have hg : a.site (origin v)=w := by
    unfold site origin coords
    rw [weak_eq,hh.2]
    rfl
  change ∀ n c d, _ at he
  simp only [Function.comp_apply,hg] at he
  have h₀ : vel w.1 w.2=0 := (evalu _ _).symm.trans hh.1.zero
  have hv := focus_trace hh.1
  let Q := mode (field w.1) w.2
  have hc (i : ℕ) : coeff i (fun r => a.gap H ((v,r),0))=Chambers.Hopf.jet H w i := by
    rw [←hg];rfl
  have hm : Chambers.Hopf.first (model r) (vertex r)/8=D4 Q := by
    change 8*D4 Q/8=D4 Q;ring
  rw [W_coeff,hc,hm]
  by_cases hd : D4 Q=0
  · have hq : Chambers.Hopf.first (model r) (vertex r)=0 := by linarith only [hm,hd]
    have hsec := (hh.1.second hq h₅).ne'
    have hs := he _ _ _ (F6 Q hd) hsec h₀ hv
    constructor
    · intro i hi
      rw [hc,hs i (by omega),zero_pow (by omega),zero_mul]
    rw [hs 2 (by decide),zero_pow (by decide),zero_mul,hd,mul_zero]
  have hs := he _ _ _ (F4 Q) hd h₀ hv
  constructor
  · intro i hi
    rw [hc,hs i (by omega),zero_pow (by omega),zero_mul]
  simpa using hs 2 (by decide)

theorem score_line (hf : Focused p) (hz : Chambers.Hopf.first (model p) (vertex p)=0) (t : ℝ) :
    score (sheet p (line (axis p) t))= -(p.q*p.A-p.k)*t := by
  have hbase : score p=0 := by
    have hh := hf.first
    rw [hz,mul_zero,eq_comm,mul_eq_zero] at hh
    exact hh.resolve_left hf.range.1.ne'
  have hb : (sheet p (line (axis p) t)).β=p.β-t := by
    have hv : (sheet p (line (axis p) t)).R (-1)=p.R (-1)-(1+p.A)*t := by
      unfold Params.R
      change p.q*p.xNull (-1)^2+(1-p.A+-1)*p.xNull (-1)+p.C*(-1)^2+(p.e+t)*(-1)+ceiling p p.A (p.e+t)=_
      rw [←hf.ceiling_eq];unfold ceiling;ring
    unfold Params.β
    rw [hv,show (sheet p (line (axis p) t)).A=p.A from rfl,
      sub_div,mul_div_cancel_left₀ t (add_pos zero_lt_one hf.range.1).ne']
  change (p.q*p.A-p.k)*_+p.k*(1+p.A)^2*p.θ=_
  rw [hb]
  unfold score at hbase
  linarith only [hbase]

theorem first_down (h₅ : Focused.strength p<5)
    (hz : Chambers.Hopf.first (model p) (vertex p)=0) :
    W (a.gap H) (axis p,0)=0 ∧ deriv (fun t => W (a.gap H) (line (axis p) t,0)) 0<0 := by
  have hv := (a.jet_weak H h₅).self_of_nhds.2
  rw [show sheet p (axis p)=p from a.focus.sheet_eq,hz,zero_div,mul_zero] at hv
  refine ⟨hv,?_⟩
  let r := fun t => sheet p (line (axis p) t)
  let X := fun t => omega (r t)
  have hr : r 0=p := by rw [show r 0=sheet p (line (axis p) 0) from rfl,line_zero];exact a.focus.sheet_eq
  have hX : 0<X 0 := by unfold X;rw [hr];exact a.focus.pos
  have hk : 0<p.q*p.A-p.k := by
    have hl := a.focus.low hz
    rw [Focused.u,div_lt_iff₀ (add_pos zero_lt_one a.focus.range.1)] at hl
    unfold Params.k
    linarith only [hl]
  let g := fun t => (2*Real.pi/X t)*(X t/(X t)^2)*(p.A*(p.q*p.A-p.k)/((X t)^3*8))
  have hpos : 0<g 0 := by have := a.range.pos;unfold g;positivity
  have hXd : DifferentiableAt ℝ X 0 := by
    have he : (r 0).field.det (vertex (r 0))≠0 := by rw [hr];exact a.focus.positive.ne'
    have hd : DifferentiableAt ℝ (fun t => (r t).field.det (vertex (r t))) 0 := by
      simp only [r,sheet,liftSheet,axis,line,fit,Params.field,FourCycles.Field.det,
        FourCycles.Poly.dx,FourCycles.Poly.dy,vertex,Params.t]
      fun_prop
    exact hd.sqrt he
  have hgd : DifferentiableAt ℝ g 0 := by unfold g;fun_prop (disch:=positivity)
  have ht : Tendsto (line (axis p)) (𝓝 0) (𝓝 (axis p)) := by
    simpa using (show Continuous (line (axis p)) by unfold line;fun_prop).tendsto 0
  have he : (fun t => W (a.gap H) (line (axis p) t,0)) =ᶠ[𝓝 0] (fun t => -(t*g t)) := by
    filter_upwards [ht.eventually (a.jet_weak H h₅), ht.eventually a.sheet_mark] with t hv hf
    have he := hf.1.first
    rw [score_line a.focus hz t] at he
    have hh : 0<X t := hf.1.pos
    rw [hv.2]
    simp only [Chambers.Hopf.pref,model_field,FourCycles.Confinement.turnTime]
    change 2*Real.pi/X t*(X t/(X t)^2)*(Chambers.Hopf.first (model (r t)) (vertex (r t))/8)=_
    change (X t)^3*Chambers.Hopf.first (model (r t)) (vertex (r t))=p.A*(-(p.q*p.A-p.k)*t) at he
    unfold g
    field_simp
    linarith only [he]
  rw [(((hasDerivAt_id' (0:ℝ)).fun_mul hgd.hasDerivAt).fun_neg.congr_of_eventuallyEq he).deriv]
  simpa using neg_neg_of_pos hpos

end Chambers.Ascend.FlatSheet.Mark
