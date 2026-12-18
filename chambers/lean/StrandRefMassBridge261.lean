/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
/- Local copy of ChamberMassBridge.lean from the manuscript archive.
   Only imports have been renamed. -/
import StrandRefBranches261
import StrandRefLoopMass261

/-!
A single monotone homoclinic trajectory yields both splitting
integrals without any auxiliary periodic orbit. The lower
sample comes directly from the two half-trajectories, and
the upper guard follows from strict convexity at the saddle.
-/
namespace ChamberMassBridge
noncomputable section
open Set Filter FourCycles
open FourCycles.Saddle FourCycles.Slide
open ChamberRight ChamberBranches
open scoped Topology
variable {p : Params}

private theorem low (c : Homoclinic p) (hp : p.saddleRange) : Active (Measure.lower p) c.M := by
  have he : (Measure.lower p).y c.M=p.A-c.M := by change p.A+(-1)*c.M=_; ring
  have ha : 0 < p.A-c.M := sub_pos.mpr c.positive
  refine ⟨⟨c.bottom,hp.1,he.symm ▸ ha,?_⟩,rfl,?_,?_⟩
  · rw [he,show (Measure.lower p).e= -1 from rfl,Perko.Chart.back_force,chart_R]
    linarith only [ChamberLoopGeometry.bottom c]
  · exact ⟨⟨c.shot (-1) (by norm_num),c.shot 1 (by norm_num)⟩⟩
  intro x hx
  have hx' : 0 < p.A-x := by linarith only [ha,hx.2]
  rw [(lower_law hp hx').1]
  exact neg_pos.mpr (heightD_left p hx' (sub_lt_self _ hx.1))

private theorem ex (c : Homoclinic p) (hp : p.saddleRange) :
    ChamberLeft.Pressure.e (ChamberRight.lower p) c.M ∈ Ioo 0 1 :=
  ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_neg_of_pos (low c hp).pos_time)⟩

/-- The adjoint with its difference normalized to one on the section. -/
def signed (c : Homoclinic p) (hp : p.saddleRange) :=
  Fits.signed c.M 1 (Ray.pair (c.branch 1 (by norm_num)) (c.branch (-1) (by norm_num)) hp (ex c hp))

def pack (c : Homoclinic p) (hp : p.saddleRange) (hq : p.q ≠ -1) (hs : slope p (p.A+c.h)<0) :
    Bundle p (signed c hp) (p.A-c.M) (p.A+c.h) (p.A+c.h) :=
  Fits.pack (Ray.initial _ _ hp (ex c hp) (c.energy 1 (by norm_num) hp) (c.energy (-1) (by norm_num) hp))
    hp c.top (low c hp) zero_lt_one le_rfl (Or.inr ⟨rfl,wall hp hq c.top c.saddle hs⟩)


theorem section_value (c : Homoclinic p) (hp : p.saddleRange) : signed c hp p.A=1 := by
  unfold signed Fits.signed
  rw [one_mul,Patch.lower (sub_lt_self _ c.bottom) le_rfl,sub_self]
  exact Interior.normal (low c hp)

theorem slope_signs (hp : p.saddleRange) (hq : 0 < p.q)
    (hA : 1 < p.A) (hC : 0 < p.C) (ha : 0 ≤ p.α)
    {b : ℝ} (hb : p.A < b) (hz : p.R b=0) :
    Saddle.slope p b < 0 ∧ 0 < deriv p.R b := by
  have hA₀ := hp.1
  have ht : 0 < p.t := by unfold Params.t; positivity
  have h₀ := hA₀.trans hb
  have h₁ := sub_pos.mpr hA
  have h₂ := sub_pos.mpr hb
  have hh : p.R p.A ≤ 0 := by
    unfold Params.α at ha
    rw [le_div_iff₀ (by positivity),zero_mul] at ha
    exact neg_nonneg.mp ha
  have he : Confinement.slope p b-(p.R b-p.R p.A)/(b-p.A) =
      (b-p.A)*(p.C+(p.A-1)*p.t/b^2+p.q*p.t^2*(b+2*p.A)/b^3) := by
    rw [p.R_expand h₀.ne',p.R_expand hA₀.ne']
    unfold Confinement.slope Confinement.c₁ Confinement.c₂
    field_simp [h₂.ne']
    ring
  have hr : 0 < Confinement.slope p b := by
    have hd : 0 < Confinement.slope p b-(p.R b-p.R p.A)/(b-p.A) := by rw [he]; positivity
    exact (div_nonneg (sub_nonneg.mpr (hh.trans_eq hz.symm)) h₂.le).trans_lt (sub_pos.mp hd)
  have hw : HasDerivAt (W p) (-S p b*Confinement.slope p b/((b-p.A)*(1+b))) b := by
    have L := hasDerivAt_id' b
    have H := ((S_deriv p h₀).neg.fun_mul (Confinement.slope_deriv p h₀.ne')).fun_div
      ((L.sub_const p.A).fun_mul (L.const_add 1)) (show (b-p.A)*(1+b)≠0 by positivity)
    refine H.congr_deriv ?_
    simp only [hz,Pi.neg_apply,mul_zero,zero_mul,zero_add,sub_zero]
    field_simp
  refine ⟨?_,by rw [(Confinement.slope_deriv p h₀.ne').deriv]; exact hr⟩
  have hd := (W_deriv_all p hp (by linarith only [hq]) h₀ hb.ne').unique hw
  apply neg_of_mul_neg_left _ (heightD_right p h₀ hb).le
  rw [hd]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (S_pos p h₀)) hr)
    (by positivity)



open ChamberAscent ChamberPressure

/-- Splitting pressures for a single homoclinic. No second object
or a priori integrability of the adjoint enters the result. -/
theorem physical (h : ChamberLoopMass.General p) (c : Homoclinic p) :
    ∃ (hp : p.saddleRange) (M m d S : ℝ), Row p.q p.A (signed c hp) M m d S ∧
      Identity p.q p.A p.α p.β p.θ M m d S ∧ 0 < M ∧ (p.α=0 → 0 < m) := by
  have hq : p.q < 1/2 := by linarith only [h.q1]
  have H : ChamberCollision.Basic p := ⟨zero_lt_one.trans h.large,h.q0,by linarith only [hq]⟩
  let hp := p.saddleRange_of_positive H.apos H.qpos H.qhi
  have hs := slope_signs hp h.q0 h.large h.C h.alpha (lt_add_of_pos_right _ c.top) c.saddle
  let V := pack c hp (by linarith only [h.q0]) hs.1
  obtain ⟨M,m,d,S,hR,hI⟩ := V.integral H hq
  have hW : Row p.q p.A (E V.f V.g) M m d S := by rwa [V.same]
  exact ⟨hp,M,m,d,S,hR,hI,ChamberLoopMass.general_loop h V.pair c.saddle hW⟩

/-- A second route via the section value of the pressure test.
There is no lower bound on β/θ other than one. -/
theorem closed (h : ChamberLoopMass.Range p.q p.A p.α p.β p.θ) (hC : 0 < p.C) (c : Homoclinic p) :
    ∃ (hp : p.saddleRange) (M m d S : ℝ), Row p.q p.A (signed c hp) M m d S ∧
      Identity p.q p.A p.α p.β p.θ M m d S ∧ 0 < M ∧ (p.α=0 → p.A*p.θ ≤ p.β → 0 < m) := by
  have hq : p.q < 1/2 := by linarith only [h.q1]
  have hA : 1 < p.A := by linarith only [h.large]
  have H : ChamberCollision.Basic p := ⟨zero_lt_one.trans hA,h.q0,by linarith only [hq]⟩
  let hp := p.saddleRange_of_positive H.apos H.qpos H.qhi
  have hs := slope_signs hp h.q0 hA hC h.alpha (lt_add_of_pos_right _ c.top) c.saddle
  let V := pack c hp (by linarith only [h.q0]) hs.1
  obtain ⟨M,m,d,S,hR,hI⟩ := V.integral H hq
  have hW : Row p.q p.A (E V.f V.g) M m d S := by rwa [V.same]
  exact ⟨hp,M,m,d,S,hR,hI,ChamberLoopMass.pressure_positive h V.pair hW⟩

#print axioms physical
#print axioms closed



/-- Apply to a row obtained by either route above. No periodic
orbit or double-root multiplicity is needed for the pole bound. -/
theorem pole (c : Homoclinic p) (hp : p.saddleRange)
    (hq : 0 < p.q) (hq' : p.q < 1/2) (hA : 1 < p.A) (hC : 0 < p.C) (ha : 0 ≤ p.α)
    {M m d S : ℝ} (W : Row p.q p.A (signed c hp) M m d S) :
    0 ≤ S ∧ ∀ v, 0 < v → p.R (-v)=0 → v/(p.A+v)*M<S := by
  have hs := slope_signs hp hq hA hC ha (lt_add_of_pos_right _ c.top) c.saddle
  let V := pack c hp (by linarith only [hq]) hs.1
  have hW : Row p.q p.A (E V.f V.g) M m d S := by rwa [V.same]
  exact ⟨V.pair.pole_nonneg hq hq' hW,
    fun v hv hr => V.pair.pole_bound hq hq' hA hv hr c.saddle hs.2.ne' hW⟩

#print axioms pole


end
end ChamberMassBridge
