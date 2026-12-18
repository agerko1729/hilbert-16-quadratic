import SctGlideReach261

/-! The prescribed velocity decreases the excess
    damping and raises three discounted lower bounds. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Glide
variable (P : Base)
def rail := step P (E P)
def hold (F : Base→ℝ) (P : Base) := Real.exp (-N P)*F P
def negD (P : Base) := -P.d
theorem cont_hold {F : Base→ℝ} (h : Continuous F) : Continuous (hold F):=
  (Real.continuous_exp.comp cn.neg).mul h
theorem r₀ : rail P 0=P:=start _ _
theorem rA : HasDerivAt (Base.a ∘ rail P) (-u P) 0 :=
    by simpa [Base.a,rail,step,E,comp_def] using (((hasDerivAt_id' (0:ℝ)).mul_const (u P)).const_sub P.a)
theorem rB : HasDerivAt (Base.b ∘ rail P) (-v P) 0 :=
    by simpa [Base.b,rail,step,E,comp_def] using (((hasDerivAt_id' (0:ℝ)).mul_const (v P)).const_sub P.b)
theorem rH : HasDerivAt (Base.h ∘ rail P) (-(w P+t P)) 0 :=
    by simpa [Base.h,rail,step,E,comp_def] using (((hasDerivAt_id' (0:ℝ)).mul_const (w P+t P)).const_sub P.h)
theorem rD : HasDerivAt (Base.d ∘ rail P) (-t P) 0 :=
    by simpa [Base.d,rail,step,E,comp_def] using (((hasDerivAt_id' (0:ℝ)).mul_const (t P)).const_sub P.d)

theorem rN : HasDerivAt (N ∘ rail P) (-DN P) 0:=by
  apply ((((rA P).sub ((rB P).const_mul 3)).sub_const 6)).congr_deriv
  unfold DN;ring
theorem rS : HasDerivAt (S ∘ rail P) (-DS P) 0:=by
  apply ((((rA P).const_mul 4).mul (rB P)).sub ((rH P).pow 2)).congr_deriv
  simp [DS,r₀];ring
theorem rFirst : HasDerivAt (Base.first ∘ rail P) (-Dfirst P) 0:=by
  have ha:=((rA P).add ((rB P).const_mul 3)).mul (rD P)
  have hb:=(((rA P).add ((rB P).const_mul 2)).sub_const 1).mul (rH P)
  apply (ha.sub hb).congr_deriv
  simp [r₀,Dfirst,c,K];ring

theorem higher {F : Base→ℝ} {d : ℝ} (h : HasDerivAt (F ∘ rail P) d 0) (hd : 0<d) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),F P<F (rail P t):=by
  have hh:=(h.sub_const (F P))
  exact (Ridge.rising (by simp [r₀]) (hh.deriv.trans_gt hd)).mono fun _ he=>sub_pos.mp he

theorem lower {F : Base→ℝ} {d : ℝ} (h : HasDerivAt (F ∘ rail P) (-d) 0) (hd : 0<d) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),F (rail P t)<F P:=by
  have hh:=h.const_sub (F P)
  exact (Ridge.rising (by simp [r₀]) (hh.deriv.trans_gt (neg_pos.mpr (neg_neg_of_pos hd)))).mono fun _ he=>sub_pos.mp he

theorem gains {F : Base→ℝ} {d : ℝ} (h : HasDerivAt (F ∘ rail P) (-d) 0) (hd : d<DN P*F P) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),hold F P<hold F (rail P t):=by
  have hc : HasDerivAt (hold F ∘ rail P) (Real.exp (-N P)*(DN P*F P-d)) 0:=by
    apply (((rN P).neg.exp).mul h).congr_deriv
    simp [r₀];ring
  exact higher P hc (mul_pos (Real.exp_pos _) (sub_pos.mpr hd))

def improves (Q : Base) := N Q<N P ∧ Q.a<P.a ∧ Q.first<P.first ∧
    hold S P<hold S Q ∧ hold negD P<hold negD Q ∧ hold Base.first P<hold Base.first Q
theorem open_improves : IsOpen {Q|improves P Q}:=
  (isOpen_lt cn continuous_const).inter ((isOpen_lt ca continuous_const).inter
    ((isOpen_lt Base.cont_first continuous_const).inter ((isOpen_lt continuous_const (cont_hold cs)).inter
      ((isOpen_lt continuous_const (cont_hold cd.neg)).inter (isOpen_lt continuous_const (cont_hold Base.cont_first))))))

variable {P} {f : Coeff}
theorem chamber.improve (h : chamber P) (hn : 0≤N P) (hp : P∈closure {Q|Own f Q})
    (ho : (field f).cycles.encard=1) : ∃ Q,improves P Q ∧ chamber Q ∧ Own f Q:=by
  apply h.march hn hp ho (open_improves P)
  obtain ⟨hk,hh,hy,hb,hd,hl,hs,hv⟩:=h.1
  have h₁:=lower P (rN P) (hb.trans hd)
  have h₂:=lower P (rA P) (show 0<u P by unfold u;have:=h.2.1;positivity)
  have h₃:=lower P (rFirst P) (show 0<Dfirst P by rw [first_law];have:=h.2.2.2.2;positivity)
  have h₄:=gains P (rS P) hs
  have he : HasDerivAt (negD ∘ rail P) (-(-t P)) 0:=(rD P).neg
  have hf : -t P<DN P*negD P:=by
    unfold t negD;linarith only [mul_lt_mul_of_neg_right hd h.2.2.2.1]
  have h₅:=gains P he hf
  have ht : Dfirst P<DN P*P.first:=by rw [first_law];linarith only [mul_lt_mul_of_pos_right hl h.2.2.2.2]
  exact h₁.and (h₂.and (h₃.and (h₄.and (h₅.and (gains P (rFirst P) ht)))))
end Chambers.Sct.Glide
