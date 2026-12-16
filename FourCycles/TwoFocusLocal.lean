module

public import FourCycles.TwoFocusChart
public import FourCycles.PhysicalRetention

@[expose] public section

/-!
# Continuity of the normal form

The parameter selector agrees locally with the formula using the
continued equilibria. At each regular parameter it is a continuous
left inverse to insertion of the normalized coefficients.
-/

namespace FourCycles.TwoFocus
open Filter Perko Retention
open scoped Topology
noncomputable section

private theorem continuous_parameters {x : Flow.Coeff} {u v : Flow.Coeff → Plane}
    {t w : Flow.Coeff → ℝ} (hu : ContinuousAt u x) (hv : ContinuousAt v x)
    (ht : ContinuousAt t x) (hw : ContinuousAt w x)
    (h₀ : w x ≠ 0) (hd : (cols (u x) (v x)).det ≠ 0) :
    ContinuousAt (fun c => parameters (Flow.field c) (u c) (v c) (t c) (w c)) x := by
  have hq {z : Flow.Coeff → Plane} (hz : ContinuousAt z x) :
      ContinuousAt (fun c => (Flow.field c).quad.eval (z c)) x := by
    have hc : Continuous (fun d : Flow.Data => (Flow.field d.1).quad.eval d.2) := by
      dsimp [Flow.field,Field.quad,Poly.quad,Field.eval,Poly.eval]
      fun_prop
    have h := hc.continuousAt.comp (continuousAt_id.prodMk hz)
    exact h
  have hp {z : Flow.Coeff → Plane} (hz : ContinuousAt z x) :
      ContinuousAt (fun c => (w c)⁻¹ • (cols (u c) (v c)).inv.apply (z c)) x := by
    apply (hw.inv₀ h₀).smul
    dsimp [Mat.inv,Mat.apply,Mat.det,cols] at hd ⊢
    apply ContinuousAt.prodMk <;> fun_prop (disch := assumption)
  have hm := hp (((hq (hu.add hv)).sub (hq hu)).sub (hq hv))
  have hy := hp (hq hv)
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact ht.div hw h₀
  · exact hm.fst
  · exact hy.fst
  · exact hm.snd
  · exact hy.snd

variable {F : Field} {a b : Plane}

private theorem tr_continuous (e : Continuation F a) :
    ContinuousAt (fun c => (Flow.field c).trace (e.point c)) (Flow.coefficients F) := by
  have ht := trace_continuous.continuousAt.comp (continuousAt_id.prodMk e.continuous)
  exact ht

private theorem det_cont (e : Continuation F a) :
    ContinuousAt (fun c => (Flow.field c).det (e.point c)) (Flow.coefficients F) := by
  have hc : Continuous (fun d : Flow.Data => (Flow.field d.1).det d.2) := by
    dsimp only [Flow.field,Field.det,Poly.dx,Poly.dy]
    fun_prop
  have hd := hc.continuousAt.comp (continuousAt_id.prodMk e.continuous)
  exact hd

private theorem continuous_normalize (h : Distinguished F a b)
    (u : Continuation F a) (v : Continuation F b) :
    ContinuousAt (fun c => normalize (Flow.field c) (u.point c) (v.point c))
      (Flow.coefficients F) := by
  have hne : b ≠ a := fun e => h.2.2.2.1.not_ge (e ▸ h.2.2.2.2.le)
  have hb := basis h.1 (sub_ne_zero.mpr hne)
  let z := fun c => v.point c - u.point c
  have hz : ContinuousAt z (Flow.coefficients F) := v.continuous.sub u.continuous
  have ht := (tr_continuous u).div_const 2
  have hw := ((det_cont u).sub (ht.pow 2)).sqrt
  have hw' : frequency (Flow.field (Flow.coefficients F)) (u.point (Flow.coefficients F)) ≠ 0 := by
    rw [Flow.field_coefficients,u.start]
    exact hb.1.ne'
  have hj : ContinuousAt (fun c => jac (Flow.field c) (u.point c) (z c)) (Flow.coefficients F) := by
    have hc : Continuous (fun d : Flow.Data × Plane => jac (Flow.field d.1.1) d.1.2 d.2) := by
      dsimp [jac,Flow.field,Poly.dx,Poly.dy]
      fun_prop
    have h := hc.continuousAt.comp ((continuousAt_id.prodMk u.continuous).prodMk hz)
    exact h
  have hv := (hw.inv₀ hw').smul ((ht.smul hz).sub hj)
  have hd : (cols (z (Flow.coefficients F))
      (second (Flow.field (Flow.coefficients F)) (u.point (Flow.coefficients F))
        (z (Flow.coefficients F)))).det ≠ 0 := by
    simpa only [z,Flow.field_coefficients,u.start,v.start] using hb.2.1
  exact continuous_parameters hz hv ht hw hw' hd

private theorem continued (h : Distinguished F a b)
    (u : Continuation F a) (v : Continuation F b) :
    ∀ᶠ c in 𝓝 (Flow.coefficients F), Distinguished (Flow.field c) (u.point c) (v.point c) := by
  obtain ⟨ha,hb,hs,ha',hb'⟩ := h
  have h₀ := ((tr_continuous u).pow 2).eventually_lt (det_cont u) (by simpa [u.start] using ha')
  have h₁ := (det_cont v).eventually_lt ((tr_continuous v).pow 2) (by simpa [v.start] using hb')
  have h₂ : ∀ᶠ c in 𝓝 (Flow.coefficients F),
      (Flow.field c).trace (v.point c) ^ 2 < 4 * (Flow.field c).det (v.point c) := by
    have hd := det_continuous.continuousAt.comp (continuousAt_id.prodMk v.continuous)
    exact ((tr_continuous v).pow 2).eventually_lt hd (by simpa [v.start] using hb.2)
  have hm := v.continuous.eventually_mem (v.openU.mem_nhds (v.start.symm ▸ v.memU))
  filter_upwards [u.sink ⟨ha,hs⟩,hm,v.unique,h₀,h₁,h₂] with c hu hv he h₀ h₁ h₂
  exact ⟨hu.1,⟨(he _ hv).mpr rfl,h₂⟩,hu.2,h₀,h₁⟩

open Classical in
/-- The unique regular parameter vector where it exists. The arbitrary
value off this set is irrelevant to the local assertions below. -/
def canonical (F : Field) : TwoFocus.Params :=
  if h : ∃ p, Represents F p then h.choose else 0

theorem Represents.canonical_eq {p : TwoFocus.Params} (hp : Represents F p) :
    canonical F = p := by
  rw [canonical,dite_eq_left (show ∃ q, Represents F q from ⟨p,hp⟩)]
  exact Represents.unique (Classical.choose_spec _) hp

theorem canonical_form {p : TwoFocus.Params} (hp : Regular p) : canonical (TwoFocus.form p) = p := by
  obtain ⟨_,e,⟨r⟩⟩ := represents_normalize hp.distinguished
  exact Represents.canonical_eq ⟨hp,e.symm.trans e,⟨r.symm.trans r⟩⟩

theorem Distinguished.near (h : Distinguished F a b) :
    ∀ᶠ c in 𝓝 (Flow.coefficients F), Represents (Flow.field c) (canonical (Flow.field c)) := by
  obtain ⟨u⟩ := continuation h.1
  obtain ⟨v⟩ := continuation h.2.1
  filter_upwards [continued h u v] with c hc
  have hr := represents_normalize hc
  rw [hr.canonical_eq]
  exact hr

theorem Distinguished.continuousAt (h : Distinguished F a b) :
    ContinuousAt (fun c => canonical (Flow.field c)) (Flow.coefficients F) := by
  obtain ⟨u⟩ := continuation h.1
  obtain ⟨v⟩ := continuation h.2.1
  apply (continuous_normalize h u v).congr
  filter_upwards [continued h u v] with c hc
  exact (represents_normalize hc).canonical_eq.symm

end
end FourCycles.TwoFocus
