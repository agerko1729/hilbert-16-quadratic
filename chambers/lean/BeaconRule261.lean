import BeaconSpeed261
open Set Filter Function MeasureTheory FourCycles
open ChamberPressure ChamberLoopBarrier ChamberNegativeRank
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Beacon
open ChamberNegativeAction (Range)
variable {f g:Branch} {p:Params} {q y x l u A h e s t:ℝ} {w:ℝ→ℝ}
def cap (q A y:ℝ):=((1+2*q)*y-2*q*A)/(y-A)^2
def base (p:Params):=B (shift p.q) p.A
theorem cap_pair (hy:0<y):r (shift q) y*K (shift q) A y=r q y*cap q A y:=by
  rw [←shift_r (q:=q) hy]
  unfold cap K shift;ring
theorem base_value (p:Params) (hy:0<y):base p y=(G p.q y)^2/(y-p.A):=by
  unfold base B shift
  rw [powG hy,r,div_mul_cancel₀ _ hy.ne',show 1-2*(p.q+1/2)= -(2*p.q) by ring]
structure Test (p:Params) where
  T:ℝ→ℝ
  flag:ℝ
  η:ℝ
  kernel:ℝ→ℝ
  move:∀ y>0,HasDerivAt T (flag*a p y) y
  center:η*G p.q p.A=T p.A*p.A*p.α
  id:∀ y>0,y≠p.A→T y*(G p.q y*U p y)-flag*r p.q y*p.R y=r p.q y*(kernel y+η*cap p.q p.A y)
  cont:∀ y>0,ContinuousAt kernel y
namespace Test
variable (c:Test p)
def nom (y:ℝ):=c.T y*G p.q y*y*p.R y/(1+y)+c.η*(G p.q y)^2
def smooth (y:ℝ):=dslope c.nom p.A y
def moveX (f:Branch) (y:ℝ):=c.T y*v p f y-c.flag*(v p f y)^2
def flux (f:Branch) (y:ℝ):=(c.moveX f y+c.T y*W p y)*f.H y
def join (f:Branch) (y:ℝ):=(c.moveX f y+c.smooth y)*f.H y-c.η*y^(1-2*shift p.q)*dslope f.H p.A y
def prog (w:ℝ→ℝ) (y:ℝ):=mass p.q w y*c.kernel y+c.η*pole (shift p.q) p.A w y
theorem root (hp:Range p):c.nom p.A=0:=by
  unfold nom
  have hk:p.R p.A= -(1+p.A)*p.α:=by
    unfold Params.α
    have hh:=hp.apos
    field_simp
  have ha:=hp.apos
  rw [hk];field_simp
  linear_combination G p.q p.A*c.center
theorem reveal (hp:Range p) (hy:0<y) (ha:y≠p.A):
    c.join f y=c.flux f y+c.η*base p y*f.H p.A:=by
  unfold join flux smooth
  rw [dslope_of_ne _ ha,dslope_of_ne _ ha,slope_def_field,slope_def_field,c.root hp]
  rw [show y^(1-2*shift p.q)=G p.q y^2 by rw [powG hy,r,div_mul_cancel₀ _ hy.ne'];unfold shift;congr 1;ring,base_value p hy]
  unfold nom W
  have hn:=sub_ne_zero.mpr ha
  field_simp;ring
theorem rate (hp:Range p) (hy:0<y) (ha:y≠p.A) (hm:f.Live p y):
    HasDerivAt (c.flux f) (r p.q y*(c.kernel y+c.η*cap p.q p.A y)*f.H y) y:=by
  rcases hm with hm|hm
  swap
  · rw [hm.self_of_nhds,mul_zero]
    apply (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [hm] with x hh;simp [flux,hh]
  obtain ⟨hv,hw⟩:=rateX hy hm
  have hT:=c.move y hy
  have hm':=(hT.fun_mul hv).fun_sub ((hv.fun_pow 2).const_mul c.flag)
  have ht:=((hm'.fun_add (hT.fun_mul (rateW hp hy ha))).fun_mul hw)
  refine ht.congr_deriv ?_
  rw [←c.id y hy ha,show c.flag*r p.q y*p.R y=c.flag*(r p.q y*p.R y) by ring,←product (p:=p) hy ha]
  have hn:=nz hy hm
  field_simp;ring
theorem gain (hp:Range p) (hy:0<y) (ha:y≠p.A) (hm:f.Live p y):
    HasDerivAt (c.join f) (c.prog f.H y) y:=by
  have hb:=bderiv (q:=shift p.q) hy ha
  change HasDerivAt (base p) _ y at hb
  have h:= (c.rate hp hy ha hm).fun_add ((hb.const_mul c.η).mul_const (f.H p.A))
  have he:c.join f=ᶠ[𝓝 y] fun x=>c.flux f x+c.η*base p x*f.H p.A:=by
    filter_upwards [eventually_gt_nhds hy,eventually_ne_nhds ha] with x hx hn;exact c.reveal hp hx hn
  refine (h.congr_of_eventuallyEq he).congr_deriv ?_
  unfold prog pole mass
  rw [cap_pair hy];ring
end Test

end Chambers.Rock.Beacon
