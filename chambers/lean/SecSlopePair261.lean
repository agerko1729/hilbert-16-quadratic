import SecRotor261

/-! At positive saddle trace the first-sign wall is
transverse to the radial coefficient. Its two sides can
be charted by the first quantity itself. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecPair.Base
variable (P : Base)

def slope := P.d+3*P.r*P.u
def edit (s : ℝ) : Base := (P.1,(P.r,s))
def dial (t : ℝ) : Base := P.edit (P.v+(t-P.first)/P.slope)

theorem edit_first (s : ℝ) : (P.edit s).first=P.first+P.slope*(s-P.v) := by
  unfold edit first slope d x u r v SecWeak.E;ring

theorem edit_id : P.edit P.v=P := rfl
theorem dial_id : P.dial P.first=P := by simp [dial,edit_id]

variable {P}
theorem dial_first (hs : P.slope≠0) (t : ℝ) : (P.dial t).first=t := by
  rw [dial,edit_first];field_simp;ring

theorem cont_dial {z : Base × ℝ} (hs : z.1.slope≠0) :
    ContinuousAt (fun w : Base × ℝ => w.1.dial w.2) z := by
  unfold dial edit first slope d x u r v SecWeak.E at *
  fun_prop (disch:=assumption)

theorem cont_first : Continuous first := by unfold first x u r v SecWeak.E;fun_prop
theorem cont_trace : Continuous d := by unfold d x r;fun_prop
theorem cont_slope : Continuous slope := by unfold slope d r x u;fun_prop

theorem Valid.near (w : P.Valid) : ∀ᶠ Q in 𝓝 P, Q.Valid := by
  have h₁ : Continuous (fun P : Base => 4*P.u-P.x^2) := by unfold x u;fun_prop
  have h₂ : Continuous a := by unfold a x u r v SecWeak.A;fun_prop
  have h₃ : Continuous (fun P : Base => 4*P.a*P.v-P.h^2) := by
    unfold a h x u r v SecWeak.A SecWeak.H;fun_prop
  filter_upwards [h₁.continuousAt.eventually_const_lt (sub_pos.mpr w.1),
    h₂.continuousAt.eventually_const_lt w.2.1,h₃.continuousAt.eventually_const_lt (sub_pos.mpr w.2.2)]
    with Q h₁ h₂ h₃
  exact ⟨sub_pos.mp h₁,h₂,sub_pos.mp h₃⟩

theorem Valid.ends (w : P.Valid) (hd : 0<P.d) (hf : P.first≤0) :
    (0<P.r ∧ 0<P.slope) ∨ (P.r<0 ∧ P.slope<0) := by
  have hu := w.pos
  have hv := w.2.bpos
  change P.d*(1+P.v)+(3*P.v-P.u-P.x*P.r)*P.r*P.u≤0 at hf
  rcases lt_trichotomy 0 P.r with hr|hr|hr
  · left;exact ⟨hr,by unfold slope;positivity⟩
  · rw [←hr,mul_zero,zero_mul,add_zero] at hf
    exact (hf.not_gt (mul_pos hd (by linarith only [hv]))).elim
  right
  refine ⟨hr,?_⟩
  by_contra! hs
  unfold slope d at hs
  have hx : 0<P.x := by unfold d at hd;linarith only [hd,hr]
  have hb : 0<3+P.u+P.x*P.r := by
    by_contra! hn
    have hm := mul_nonpos_of_nonpos_of_nonneg hn (show 0≤1+3*P.u by linarith only [hu])
    nlinarith only [hm,mul_nonneg hs hx.le,w.1,hu,sq_nonneg P.u]
  unfold d at hf
  linarith only [hf,mul_nonneg hs (show 0≤1+P.v by linarith only [hv]),
    mul_neg_of_pos_of_neg hb (mul_neg_of_neg_of_pos hr hu)]

theorem Valid.transverse (w : P.Valid) (hd : 0<P.d) (hf : P.first≤0) : P.slope≠0 :=
  (w.ends hd hf).elim (fun h => h.2.ne') (fun h => h.2.ne)

theorem dial_limit (P : Base) : Tendsto P.dial (𝓝 P.first) (𝓝 P) := by
  have hc : Continuous P.dial := by unfold dial edit;fun_prop
  simpa only [dial_id] using hc.tendsto P.first

end Chambers.SecPair.Base
