import AscendPullSlope261

/-! The correction and its logarithmic derivative are
uniformly bounded after multiplication by one plus the
ordinate. This uses the closed angular-slope bound. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Pull
open FourCycles (Params)
open FourCycles.Variation (κ lam)
open Ascend (LargerSide Base)
open Flight (wing rateQ)
variable {p : Params} (u : Flight p.flipped) {y : ℝ}

abbrev W := Base × ℝ
def shade (y : ℝ) : W := (u.sheet y,res p.flipped (u.tangent y) y/(1+y))
def kWeight (p : Params) (m x : ℝ) :=
  ((1+p.q)*p.t*m+lam p-G p*off p.flipped)*(1-x)+
    (-G p*m-p.A*p.C)*x-κ p*x*(1-x)
def mWeight (r : Params) (m x : ℝ) :=
  (1-2*r.k*m)*x^2+(1-r.A+(2*r.q-1)*off r)*x*(1-x)-(g r+2*r.q*dip r)*(1-x)^2
def vWeight (r : Params) (v : Base) (m x : ℝ) :=
  (v.2.1-v.1*m+((2*r.q-1)*m+1)*r.t*v.1)*x + RV r v m 0*(1-x)
def qWeight (r : Params) (v : Base) (x : ℝ) := r.t*v.1*(1-(1-x)/(1+r.q))

def size (p : Params) (z : W) :=
  (factor p*z.2 + kWeight p z.1.2.1 z.1.1) / rateQ p.flipped z.1

def rise (p : Params) (z : W) :=
  let x := z.1.1
  let m := z.1.2.1
  let n := z.1.2.2
  (vWeight p.flipped (V p) m x - κ p*x*(p.q-(1-x))^2 +
    size p z*(mWeight p.flipped m x-n*x^2) - n*qWeight p.flipped (V p) x) / rateQ p.flipped z.1

theorem size_eq (hy : 0<y) : size p (shade u y)=(1+y)*shape p (u.tangent y) y := by
  unfold size shade shape
  rw [u.rate_eq hy]
  have := u.run_pos hy
  unfold kWeight H K Flight.sheet wing
  field_simp;ring

theorem rise_eq (hy : 0<y) : rise p (shade u y)=(1+y)*tilt p (u.tangent y) (u.ratioTerm y) y := by
  unfold rise
  rw [size_eq u hy]
  unfold shade tilt
  rw [u.rate_eq hy]
  have := u.run_pos hy
  have hp := u.good.positive
  unfold vWeight mWeight qWeight Rm RV QV square Flight.sheet wing
  field_simp;ring

theorem size_reg {z : W} (h : 0<rateQ p.flipped z.1) : ContinuousAt (size p) z := by
  unfold size kWeight
  refine ContinuousAt.div ?_ ?_ h.ne'
  · fun_prop
  unfold rateQ;fun_prop

theorem rise_reg {z : W} (h : 0<rateQ p.flipped z.1) : ContinuousAt (rise p) z := by
  have hs := size_reg h
  unfold rise vWeight qWeight mWeight RV
  refine ContinuousAt.div ?_ ?_ h.ne'
  · fun_prop
  unfold rateQ;fun_prop

theorem bound (hs : u.firstValue≤slope u.b) :
    ∃ C, 0<C ∧ ∀ y, 0<y →
      |(1+y)*shape p (u.tangent y) y|≤C ∧
      |(1+y)*tilt p (u.tangent y) (u.ratioTerm y) y|≤C := by
  obtain ⟨D,hD⟩ := u.res_bounded hs
  let S := u.swept ×ˢ Icc (0:ℝ) D
  let f := fun z : W => max |size p z| |rise p z|
  have hc : ContinuousOn f S := by
    intro z hz
    have hr := u.rate_pos hz.1
    have hh : ContinuousAt f z := (size_reg hr).abs.max (rise_reg hr).abs
    exact hh.continuousWithinAt
  obtain ⟨B,hB⟩ := ((u.swept_compact.prod isCompact_Icc).image_of_continuousOn hc).bddAbove
  refine ⟨max 1 B,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun y hy => ?_⟩
  have hv : shade u y∈S := ⟨u.sheet_mem hy,hD y hy⟩
  have h := (hB (mem_image_of_mem f hv)).trans (le_max_right (1:ℝ) B)
  unfold f at h
  rw [size_eq u hy,rise_eq u hy,max_le_iff] at h
  exact h

end Chambers.Bautin.Sky.Pull