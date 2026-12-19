import StrandRefNegativeAction261
open Set Filter Function MeasureTheory FourCycles
open ChamberPressure ChamberLoopBarrier ChamberNegativeRank
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Beacon
open ChamberNegativeAction (Range)
variable {f g:Branch} {p:Params} {q y x l u A h e s t:ℝ} {w:ℝ→ℝ}
def G (q y:ℝ):=y^(-q)
def H (p:Params) (y:ℝ):=G p.q y*(y/(1-p.q)+(p.A-1)/p.q+p.A/((1+p.q)*y))
def v (p:Params) (f:Branch) (y:ℝ):=G p.q y*f.X y/y
def a (p:Params) (y:ℝ):=G p.q y*p.h y/y
def W (p:Params) (y:ℝ):=G p.q y*y*p.R y/((y-p.A)*(1+y))
def V (p:Params) (y:ℝ):=p.C*y+(1+p.q)*(1-p.A)*p.t^2-p.q*p.A*p.t^2/y-
  p.α*y/(y-p.A)-p.β*y/(1+y)
def U (p:Params) (y:ℝ):=(1-p.q)*p.C+p.q*(1+p.q)*p.t^2*((p.A-1)/y+p.A/y^2)+
  p.α*(p.A/(y-p.A)^2+p.q/(y-p.A))+p.β*(-1/(1+y)^2+p.q/(1+y))
theorem form (hp:Range p) (hy:0<y) (ha:y≠p.A):W p y=G p.q y*V p y:=by
  have ht:=hp.qpos.ne'
  have hv:1+p.q*2≠0:=by linarith [hp.qpos]
  have hn:=sub_ne_zero.mpr ha
  unfold W V
  rw [p.R_expand hy.ne',p.interpolate_j hp.apos ht,p.interpolate_e hp.apos ht]
  unfold Params.t
  field_simp;ring
theorem powG (hy:0<y):G q y^2=r q y*y:=by
  rw [r,div_mul_cancel₀ _ hy.ne',G,pow_two,←Real.rpow_add hy];congr 1;ring
theorem rateG (hy:0<y):HasDerivAt (G q) (-q*G q y/y) y:=by
  refine (Real.hasDerivAt_rpow_const (p:= -q) (.inl hy.ne')).congr_deriv ?_
  rw [Real.rpow_sub_one hy.ne',G];ring
theorem rateH (hp:Range p) (hy:0<y):HasDerivAt (H p) (a p y) y:=by
  have hk:0<1-p.q:=by linarith only [hp.upper]
  have hb:0<1+p.q:=by linarith only [hp.lower]
  have hn:=hp.upper.ne
  let d:=hasDerivAt_id' y
  have hz:=((d.div_const (1-p.q)).add_const ((p.A-1)/p.q)).fun_add
    ((hasDerivAt_const y p.A).fun_div (d.const_mul (1+p.q)) (mul_pos hb hy).ne')
  refine ((rateG (q:=p.q) hy).fun_mul hz).congr_deriv ?_
  unfold a Params.h
  field_simp;ring
theorem rateW (hp:Range p) (hy:0<y) (ha:y≠p.A):HasDerivAt (W p) (G p.q y*U p y) y:=by
  have he:W p =ᶠ[𝓝 y] fun x=>G p.q x*V p x:=by
    filter_upwards [eventually_gt_nhds hy,eventually_ne_nhds ha] with x hx ha
    exact form hp hx ha
  have hf:=sub_ne_zero.mpr ha
  let d:=hasDerivAt_id' y
  have hz:=(((((d.const_mul p.C).add_const ((1+p.q)*(1-p.A)*p.t^2)).fun_sub
    ((hasDerivAt_const y (p.q*p.A*p.t^2)).fun_div d hy.ne')).fun_sub
    ((d.const_mul p.α).fun_div (d.sub_const p.A) hf)).fun_sub
    ((d.const_mul p.β).fun_div (d.const_add 1) (add_pos one_pos hy).ne'))
  refine (((rateG (q:=p.q) hy).fun_mul hz).congr_of_eventuallyEq he).congr_deriv ?_
  unfold U
  field_simp;ring
theorem product (hy:0<y) (ha:y≠p.A):a p y*W p y=r p.q y*p.R y:=by
  have hn:=sub_ne_zero.mpr ha
  unfold a W Params.h
  field_simp
  rw [powG hy];ring
theorem nz (hy:0<y) (hm:f.Motion p y):v p f y≠0:=
  div_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hy _).ne' hm.moves) hy.ne'
theorem rateX (hy:0<y) (hm:f.Motion p y):
    HasDerivAt (v p f) (a p y+r p.q y*p.R y/v p f y) y ∧ HasDerivAt f.H (-a p y*f.H y/v p f y) y:=by
  have hn:=hm.moves
  have hg:0<G p.q y:=Real.rpow_pos_of_pos hy _
  constructor
  · refine ((((rateG (q:=p.q) hy).fun_mul hm.curve).fun_div (hasDerivAt_id' y) hy.ne')).congr_deriv ?_
    unfold a Branch.speedD v
    rw [show r p.q y=G p.q y^2/y from (eq_div_iff hy.ne').mpr (powG hy).symm]
    field_simp;ring
  refine hm.adjoint.congr_deriv ?_
  unfold a Branch.weightD v
  field_simp

end Chambers.Rock.Beacon
