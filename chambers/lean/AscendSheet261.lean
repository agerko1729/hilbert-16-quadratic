import AscendHeight261
import AscendPhase261

/-! Perturb the first focal quantity on the zero-trace sheet,
strictly increasing both the first and second affine coordinates. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles (Params)
open Bautin (model)
variable {p : Params}

def liftSheet (p : Params) (z : Plane) : Base := (z.1,z.2,ceiling p z.1 z.2)
def sheet (p : Params) (z : Plane) := fit p (liftSheet p z)
theorem lift_continuous (p : Params) : Continuous (liftSheet p) := by
  unfold liftSheet ceiling
  fun_prop
theorem vertex_reg (p : Params) (v : Base) : AnalyticAt ℝ (fun w => vertex (fit p w)) v := by
  change AnalyticAt ℝ (fun w : Base => (-p.t,w.1)) v
  exact analyticAt_const.prod analyticAt_fst

theorem Focused.ceiling_eq (h : Focused p) : ceiling p p.A p.e=p.j := by
  have hv := h.pole
  rw [Params.α,height_eq h.range,div_eq_zero_iff] at hv
  have hh := hv.resolve_right (add_pos zero_lt_one h.range.1).ne'
  exact (sub_eq_zero.mp (neg_eq_zero.mp hh)).symm

theorem Focused.sheet_eq (h : Focused p) : sheet p (p.A,p.e)=p := by
  unfold sheet liftSheet
  rw [h.ceiling_eq]
  rfl

theorem Focused.zero (h : Focused p) : p.field.eval (vertex p)=0 := by
  have hv : p.xNull p.A= -p.t := by rw [p.xNull_eq];field_simp [h.range.1.ne']
  rw [vertex,←hv,p.field_nullcline h.range.1.ne',height_eq h.range]
  simp [height,base,h.ceiling_eq,show ((0,0):Plane)=0 from rfl]

theorem Focused.weak (h : Focused p) : p.field.trace (vertex p)=0 := by
  rw [Params.mark_trace h.range (show 0<(vertex p).2 from h.range.1) h.zero]
  simp [Params.h,vertex]

theorem beta_cont (p : Params) (v : Base) (h : 0<v.1) :
    ContinuousAt (fun u => (fit p u).β) v := by
  simp only [Params.β,Params.R,Params.xNull_eq,fit,Params.t]
  fun_prop (disch:=positivity)
theorem score_cont (p : Params) (v : Base) (h : 0<v.1) :
    ContinuousAt (fun u => score (fit p u)) v := by
  have hb := beta_cont p v h
  change ContinuousAt (fun u => (p.q*u.1-p.k)*(fit p u).β+p.k*(1+u.1)^2*p.θ) v
  fun_prop

theorem Focused.close_sheet (h : Focused p) (hp : OneSide p) :
    ∀ᶠ w in 𝓝 (p.A,p.e), OneSide (sheet p w) ∧ Focused (sheet p w) := by
  have he : liftSheet p (p.A,p.e)=base p := by simp [liftSheet,h.ceiling_eq,base]
  have hv : ContinuousAt (fun v => (fit p v).field.det (vertex (fit p v))) (base p) := by
    simp only [fit,Params.field,FourCycles.Field.det,FourCycles.Poly.dx,FourCycles.Poly.dy,vertex,Params.t]
    fun_prop
  have hnear := (lift_continuous p).tendsto (p.A,p.e)
  rw [he] at hnear
  filter_upwards [continuousAt_fst.eventually_mem (Ioi_mem_nhds hp.pos),
    hnear.eventually (hv.eventually_mem (Ioi_mem_nhds h.positive)),
    hnear.eventually ((beta_cont p (base p) hp.pos).eventually_mem (Ioi_mem_nhds h.amplitude))]
    with w hA hd hb
  have ha : OneSide (sheet p w) := one_fit hp hA
  have hα : (sheet p w).α=0 := by
    rw [Params.α,height_eq ha.hp]
    change -(ceiling p w.1 w.2-ceiling p w.1 w.2)/_=0
    simp
  exact ⟨ha,⟨ha.hp,h.q,h.k,hα,h.scale,hb⟩,hd⟩

theorem Focused.bias_neg (h : Focused p) (hf : Hopf.first (model p) (vertex p)=0)
    {e : ℝ} (he : p.e<e) : score (sheet p (p.A,e))<0 := by
  have hpos : 0<p.q*p.A-p.k := by
    have hl := h.low hf
    rw [Focused.u,div_lt_iff₀ (add_pos zero_lt_one h.range.1)] at hl
    unfold Params.k
    linarith only [hl]
  have hbase : score p=0 := by
    have hh := h.first
    rw [hf,mul_zero,eq_comm,mul_eq_zero] at hh
    exact hh.resolve_left h.range.1.ne'
  have hb : (sheet p (p.A,e)).β<p.β := by
    apply (div_lt_div_iff_of_pos_right (add_pos zero_lt_one h.range.1)).mpr
    have hv : (sheet p (p.A,e)).R (-1)=p.R (-1)-(1+p.A)*(e-p.e) := by
      unfold Params.R
      change p.q*p.xNull (-1)^2+(1-p.A+-1)*p.xNull (-1)+p.C*(-1)^2+e*(-1)+ceiling p p.A e=_
      rw [←h.ceiling_eq]
      unfold ceiling
      ring
    rw [hv]
    exact sub_lt_self _ (mul_pos (add_pos zero_lt_one h.range.1) (sub_pos.mpr he))
  rw [←hbase]
  exact add_lt_add_left (mul_lt_mul_of_pos_left hb hpos) _

theorem Focused.move (h : Focused p) (hp : OneSide p) (hf : Hopf.first (model p) (vertex p)=0)
    {P : Base → Prop} (hP : ∀ᶠ v in 𝓝 (base p), P v) :
    ∃ v, p.A<v.1 ∧ p.e<v.2.1 ∧ OneSide (fit p v) ∧ Focused (fit p v) ∧
      Hopf.first (model (fit p v)) (vertex (fit p v))<0 ∧ P v := by
  have he : liftSheet p (p.A,p.e)=base p := by simp [liftSheet,h.ceiling_eq,base]
  rw [←he] at hP
  obtain ⟨A,hA,B,hB,hU⟩ := mem_nhds_prod_iff.mp ((h.close_sheet hp).and
    ((lift_continuous p).continuousAt.eventually hP))
  obtain ⟨e,he,hb⟩ := (eventually_mem_nhdsWithin.and
    (show ∀ᶠ x in 𝓝[>] p.e, x∈B from nhdsWithin_le_nhds hB)).exists
  have hs := h.bias_neg hf he
  have hc : ContinuousAt (fun a => score (sheet p (a,e))) p.A :=
    ((score_cont p (liftSheet p (p.A,e)) hp.pos).comp (lift_continuous p).continuousAt).comp
      (f:=fun a : ℝ => (a,e)) (x:=p.A) (continuousAt_id.prodMk continuousAt_const)
  obtain ⟨a,ha,hb',hh⟩ := (eventually_mem_nhdsWithin.and
    ((show ∀ᶠ x in 𝓝[>] p.A, x∈A from nhdsWithin_le_nhds hA).and
      ((hc.eventually_mem (Iio_mem_nhds hs)).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨⟨h₀,h₁⟩,h₂⟩ := hU (show (a,e)∈A ×ˢ B from ⟨hb',hb⟩)
  have hi := h₁.first.symm ▸ mul_neg_of_pos_of_neg h₀.pos hh
  exact ⟨liftSheet p (a,e),ha,he,h₀,h₁,neg_of_mul_neg_right hi (pow_nonneg h₁.pos.le _),h₂⟩

end Chambers.Ascend
