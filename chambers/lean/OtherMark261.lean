import DegreeZeroTests261

/-! A second orbit forces a second equilibrium on the same side
    with compatible trace sign. Zeros of the restoring polynomial
    are located on the far side of the damping interval. -/
open Set FourCycles
noncomputable section
namespace ChamberInputs
namespace Other
variable {p : DoubleParams} {m : Plane} {y : ℝ}

def point (p : DoubleParams) (y : ℝ) : Plane := (-p.chart.g/y,y)

theorem zero (hy : 0<y) (he : p.R y=0) : p.field.eval (point p y)=0 := by
  apply Prod.ext
  · exact he
  simp [point,DoubleParams.field,Perko.Chart.field,Field.eval,Poly.eval,hy.ne']

theorem trace (hp : p.regular) (he : p.field.eval m=0) (ha : 0<m.2) :
    p.field.trace m= -p.A m.2/m.2 := by
  have hv : m.1*m.2 + p.chart.g = 0 := by
    have h := congrArg Prod.snd he
    simpa [DoubleParams.field,Perko.Chart.field,Field.eval,Poly.eval] using h
  have hx : m.1 = -p.chart.g / m.2 := (eq_div_iff ha.ne').mpr (by linarith)
  rw [←p.damping_eq hp ha.ne']
  dsimp only [DoubleParams.field,Perko.Chart.field,Field.trace,Poly.dx,Poly.dy,Perko.Chart.damping]
  rw [hx];ring

theorem nonpos (hp : p.regular) (he : p.field.eval m=0) (ha : 0<m.2)
    (h : m.2≤1 ∨ p.K≤m.2) : p.field.trace m≤0 := by
  rw [trace hp he ha]
  apply div_nonpos_of_nonpos_of_nonneg _ ha.le
  apply neg_nonpos.mpr
  rcases h with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (h.trans hp.1.le))
  exact mul_nonneg (sub_nonneg.mpr (hp.1.le.trans h)) (sub_nonneg.mpr h)

def quartic (p : DoubleParams) (t y : ℝ) :=
  p.q*p.chart.g^2*t^4 - (1+p.K)*p.chart.g*t^3*y + (p.chart.g+p.j)*t^2*y^2
    + p.e*t*y^3 + p.C*y^4

theorem eval {t : ℝ} (ht : t≠0) (hy : y≠0) :
    quartic p t y=t^2*y^2*p.R (y/t) := by
  unfold quartic DoubleParams.R Perko.Chart.R
  simp only [Perko.Chart.field,Poly.eval,DoubleParams.chart]
  generalize p.K/(1+2*p.q) = G
  field_simp;ring

theorem small (hp : p.regular) (hq : p.q<0) (hu : 0<p.U) :
    ∃ y ∈ Ioc 0 1, p.R y=0 := by
  have hK : 0<p.K := zero_lt_one.trans hp.1
  have hg : p.chart.g≠0 := div_ne_zero hK.ne' hp.2.2.2.2
  have h₀ : quartic p 1 0<0 := by
    simpa [quartic] using mul_neg_of_neg_of_pos hq (sq_pos_of_ne_zero hg)
  have hv : 0<p.R 1 := (div_pos_iff_of_pos_right (sub_pos.mpr hp.1)).mp hu
  have h₁ : 0≤quartic p 1 1 := by rw [eval one_ne_zero one_ne_zero];simpa using hv.le
  have hc : Continuous (quartic p 1) := by unfold quartic;fun_prop
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn ⟨h₀.le,h₁⟩
  have ht : 0<x := hx.1.lt_of_ne (fun e => h₀.ne (e.symm ▸ he))
  rw [eval one_ne_zero ht.ne',div_one] at he
  exact ⟨x,⟨ht,hx.2⟩,(mul_eq_zero.mp he).resolve_left (by positivity)⟩

theorem large (hp : p.regular) (hC : 0<p.C) (hv : 0≤p.V) :
    ∃ y ≥ p.K, p.R y=0 := by
  have hK : 0<p.K := zero_lt_one.trans hp.1
  have h₀ : 0<quartic p 0 p.K := by
    simpa [quartic] using mul_pos hC (pow_pos hK 4)
  have hr : p.R p.K≤0 := neg_nonneg.mp ((le_div_iff₀ (sub_pos.mpr hp.1)).mp hv |>.trans' (by simp))
  have h₁ : quartic p 1 p.K≤0 := by
    rw [eval one_ne_zero hK.ne',div_one]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hr
  have hc : Continuous (fun t => quartic p t p.K) := by unfold quartic;fun_prop
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn ⟨h₁,h₀.le⟩
  change quartic p x p.K=0 at he
  have ht : 0<x := hx.1.lt_of_ne (fun e => h₀.ne' (e.symm ▸ he))
  rw [eval ht.ne' hK.ne'] at he
  exact ⟨p.K/x,(le_div_iff₀ ht).mpr (mul_le_of_le_one_right hK.le hx.2),
    (mul_eq_zero.mp he).resolve_left (by positivity)⟩

theorem companion (hp : p.regular) (hq : p.q<0 ∨ 1<p.q) (hl : p.L < -1/(4*(1+2*p.q)^2))
    (hm : p.field.eval m=0) (hy : 0<m.2) (ht : p.field.trace m≠0)
    (hn : ¬(p.field.nest m).Subsingleton) :
    ∃ n, p.field.eval n=0 ∧ 0<n.2 ∧ n≠m ∧ 0≤p.field.trace n*p.field.trace m := by
  rcases (one_double_multiple hp hq hl hy ht hn).2 with ⟨hq,hk,hu,_⟩|⟨hq,hk,_,hv⟩
  · obtain ⟨x,hx,he⟩ := small hp hq hu
    have he' := zero hx.1 he
    have hnm : point p x≠m := fun e => (hx.2.trans_lt (hp.1.trans hk)).ne (congrArg Prod.snd e)
    exact ⟨_,he',hx.1,hnm,mul_nonneg_of_nonpos_of_nonpos
      (nonpos hp he' hx.1 (.inl hx.2)) (nonpos hp hm hy (.inr hk.le))⟩
  have hC : 0<p.C := by
    by_contra! hc
    have ha := p.L_neg hp hl
    have hq' : 0<p.q := zero_lt_one.trans hq
    exact ha.not_ge (add_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hq.le) hc)
      (by positivity))
  obtain ⟨x,hx,he⟩ := large hp hC hv
  have hx' := (zero_lt_one.trans hp.1).trans_le hx
  have he' := zero hx' he
  have hnm : point p x≠m := fun e => (((hk.trans hp.1).trans_le hx)).ne' (congrArg Prod.snd e)
  exact ⟨_,he',hx',hnm,mul_nonneg_of_nonpos_of_nonpos
    (nonpos hp he' hx' (.inr hx)) (nonpos hp hm hy (.inl hk.le))⟩

end Other
end ChamberInputs
