import SkiesCoastRecover261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast
open Chambers.Affine Trine Chart Wheel
variable {w:Data} {F:ℝ→Data} {s t:ℝ} {n:ℕ}
def eve (w:Data):=(atRate w 0).m
def even (w:Data):=w.skew (-w.m)
def Level (w:Data):=¬neutral (even w).f
def Plain (w:Data):=ell w≠0 ∧ eve w≠0
theorem skew_even (w:Data) (t:ℝ):even (w.skew t)=even w:=by
  unfold even Data.skew Data.m Data.N;congr 1;ring
theorem even_m (w:Data):(even w).m=0:=by unfold even Data.skew Data.m Data.N;ring
theorem eve_m (w:Data):eve w=w.C*(rise w*w.C-w.D):=by
  unfold eve atRate Data.skew Data.m rate Data.U₁ Data.N rise Data.D;ring
theorem open_test (hc:Data.Smooth F t):ContinuousAt (fun x=>test (F x)) t:=by
  rcases hc with ⟨hk,ha,hb,hC,hv,hd⟩;unfold test;fun_prop
theorem open_eve (hc:Data.Smooth F t):ContinuousAt (fun x=>eve (F x)) t:=by
  rcases hc with ⟨hk,ha,hb,hC,hv,hd⟩;simp only [eve_m,rise,Data.D];fun_prop
theorem open_ell (hc:Data.Smooth F t) (hr:(F t).Roots):ContinuousAt (fun x=>ell (F x)) t:=by
  rcases hc with ⟨hk,ha,hb,hC,hv,hd⟩;have hi:2*(F t).k+1≠0:=(rise_pos hr).ne'
  unfold ell balance span split rise Data.D;fun_prop
theorem Level.on (he:Level w) (ht:(route w t).m=0):¬neutral (route w t).f:=by
  have hv:even (route w t)=even w:=skew_even _ _
  rw [even,ht,neg_zero,Data.skew_zero] at hv
  rw [hv];exact he
theorem even_wind (y:Data) (hr:y.Roots) {g:ℝ→Coeff} (hv:g 0=y.f) (hg:ContinuousAt g 0)
    (hc:∀u,Rect (g u)) (hm:∀u,g u 4=0) (ht:∃ᶠ u in 𝓝 (0:ℝ),¬neutral (g u)):
    ∃W:ℝ→Data,Data.Smooth W 0 ∧ W 0=y ∧ ∃ᶠ u in 𝓝 (0:ℝ),(W u).Roots ∧ Level (W u):=by
  obtain ⟨W,hW,h₀,hv',he⟩:=reassemble hr hg hv
  refine ⟨W,hW,h₀,(ht.and_eventually he).mono ?_⟩
  rintro u ⟨hh,he⟩
  obtain ⟨hr,ha⟩:=he (hc u)
  have he:(W u).m=0:=by rw [hv',hm u,mul_zero]
  refine ⟨hr,?_⟩
  unfold Level even;rw [he,neg_zero,Data.skew_zero];exact mt ha.orbital.carry_neutral hh

theorem even_drift {f:Coeff} (hr:Rect f) (t:ℝ):Rect (Unfold.drift f t):=by
  simpa [Rect,Unfold.drift] using hr
end Chambers.Skies.Median.Coast