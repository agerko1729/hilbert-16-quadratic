import SctWallEdge261

/-! Preventing an angular double root by increasing
    the saddle trace by an exponentially decaying amount. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecWeak.Contact.Motion
open Sct (Base)
variable (m : Motion) (L r : ℝ)

def small (s : ℝ) := r*Real.exp (-L*s)
def inner : Variation where
  K:=m.K
  B s:=m.B (-s)
  H s:=-m.H (-s)
  D s:=-m.D (-s)-small L r s
  sB:=m.smoothB.comp contDiff_neg
  sH:=(m.smoothH.comp contDiff_neg).neg
  sD:=(m.smoothD.comp contDiff_neg).neg.sub (by unfold small;fun_prop)

def offset (s : ℝ) := (m.edge s).lower (m.D (-s)+small L r s)

theorem inner_model (s : ℝ) :
    (m.inner L r).model s ((m.inner L r).D s)=(m.offset L r s).W := by
  change S _ _ _ (-m.D (-s)-small L r s)=S _ _ _ (-(m.D (-s)+small L r s))
  rw [neg_add,sub_eq_add_neg]
  rfl

theorem inner_react (s x y : ℝ) :
    (m.inner L r).reaction s (x,y)=m.intensity s*(x-m.T (-s)*y)^2+
      small L r s*(L*m.density (-s) (x,-y)+x*(3*m.gain (-s)*x+m.push (-s)*y)/3) := by
  have hb : (m.inner L r).gain s= -m.gain (-s) := by
    exact ((m.b_diff (-s)).comp s (hasDerivAt_neg s)).deriv.trans (mul_neg_one _)
  have hh : (m.inner L r).push s=m.push (-s) := by
    exact ((m.h_diff (-s)).comp s (hasDerivAt_neg s)).neg.deriv.trans (by ring)
  have hd : (m.inner L r).speed s=m.speed (-s)+L*small L r s := by
    have he := (((hasDerivAt_id' s).const_mul (-L)).exp).const_mul r
    exact ((m.flow_edge s).neg.sub he).deriv.trans (by unfold small;ring)
  rw [Variation.reaction,hb,hd,hh]
  have he:=m.cubic_speed (-s) x (-y)
  change ((m.K*y+(-m.D (-s)-small L r s)*x)*(3*(-m.gain (-s))*x-m.push (-s)*y)+
      3*(m.speed (-s)+L*small L r s)*SecWeak.D (m.A (-s)) (m.B (-s)) (-m.H (-s)) (x,y))/3=_
  dsimp only [intensity,density,SecWeak.D] at *
  linear_combination he/3

def improved (e s : ℝ) :=
  Gap (m.A (-s)+e*m.gain (-s)) (m.B (-s)) (-m.H (-s)+e*m.push (-s)/3)

theorem open_improved : IsOpen {u : Plane | m.improved u.1 u.2} := by
  have :=m.cA;have :=m.cB;have :=m.cGain;have :=m.cH;have :=m.cPush
  have ha : Continuous (fun u : Plane => m.A (-u.2)+u.1*m.gain (-u.2)) := by fun_prop
  have hb : Continuous (fun u : Plane => m.B (-u.2)) := by fun_prop
  have hh : Continuous (fun u : Plane => -m.H (-u.2)+u.1*m.push (-u.2)/3) := by fun_prop
  exact (isOpen_lt continuous_const ha).inter (isOpen_lt (hh.pow 2) ((continuous_const.mul ha).mul hb))

variable {m L r} {e s : ℝ}

theorem improved.clear (h : m.improved e s) (he : 0<e) (hr : 0<r) (hs : m.clearEdge s) :
    (m.inner (1/e) r).Clear s := by
  rintro ⟨x,y⟩
  rw [inner_react]
  have hk : 0≤SecWeak.D (m.A (-s)+e*m.gain (-s)) (m.B (-s)) (-m.H (-s)+e*m.push (-s)/3) (x,y) := by
    by_cases hv : (x,y)=0
    · rw [hv];simp [SecWeak.D]
    exact (Gap.pos h hv).le
  apply add_nonneg (mul_nonneg hs.2.1.le (sq_nonneg _))
  apply mul_nonneg (mul_pos hr (Real.exp_pos _)).le
  apply nonneg_of_mul_nonneg_right _ he
  convert hk using 1
  unfold density SecWeak.D
  field_simp;ring

theorem inner_road (hs : 0≤s) (hc : ∀ t∈Icc 0 s,m.clearEdge t) :
    ∃ L, ∀ r>0, (m.inner L r).Road s := by
  have he : ∀ᶠ e in 𝓝 (0:ℝ), ∀ t∈Icc 0 s,m.improved e t := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    apply m.open_improved.eventually_mem
    simpa [improved] using (hc t ht).1
  obtain ⟨e,he,h⟩ := ((eventually_mem_nhdsWithin (s:=Ioi (0:ℝ))).and
    (he.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨1/e,fun r hr=>⟨hs,fun t ht=>⟨(h t ht).clear he hr (hc t ht),(hc t ht).1⟩⟩⟩
end Chambers.SecWeak.Contact.Motion