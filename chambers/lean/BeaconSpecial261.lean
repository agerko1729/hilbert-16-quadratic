import BeaconKernel261
open Set Filter Function MeasureTheory FourCycles
open ChamberPressure ChamberLoopBarrier ChamberNegativeRank
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Beacon
open ChamberNegativeAction (Range)
variable {f g:Branch} {p:Params} {q y x l u A h e s t:ℝ} {w:ℝ→ℝ}
def S (p:Params):=(1-p.q)*p.C+p.q*(1+p.q)*p.t^2
def P (p:Params):=((p.A-1)*S p/p.q+p.α+p.β)/(1-p.q)
def Q (p:Params):=2*(p.A*S p/(1+p.q)+p.A*p.α-p.β)/(1-p.q)
def inn (q A:ℝ):=A*(1+q)-(1-q)
def out (q A:ℝ):=A*(1-q)-(1+q)
def den (q:ℝ):=q*(1-q)*(1+q)
def poleGain (p:Params):=p.A*p.α*inn p.q p.A/den p.q
def shadeGain (p:Params):=p.β*out p.q p.A/den p.q
def discard (q y:ℝ):=1/(1+y)^2-(1+2*q)/(1+y)
def cost (p:Params) (y:ℝ):=P p*y+Q p+shadeGain p*discard p.q y
def size (p:Params) (y:ℝ):= y/(1-p.q)+(p.A-1)/p.q+p.A/((1+p.q)*y)
theorem formula (hp:Range p) (hy:0<y) (ha:y≠p.A):
    p.R y=V p y*(y-p.A)*(1+y)/y:=by
  have hn:=sub_ne_zero.mpr ha
  have he:=form hp hy ha
  have hg:0<G p.q y:=Real.rpow_pos_of_pos hy _
  unfold W at he
  field_simp at he ⊢
  linarith only [he]
theorem large (hp:Range p):den p.q≠0:=mul_ne_zero
   (mul_ne_zero hp.upper.ne (by linarith [hp.upper])) (by linarith [hp.lower])
set_option maxHeartbeats 2000000 in
theorem Laurent (hp:Range p) (hy:0<y) (ha:y≠p.A):
    size p y*y*U p y-p.R y=cost p y+poleGain p*cap p.q p.A y:=by
  rw [formula hp hy ha]
  have hn:=sub_ne_zero.mpr ha
  have hf:0<1-p.q:=by linarith only [hp.upper]
  have hk:0<1+p.q:=by linarith only [hp.lower]
  have hj:=hp.upper.ne
  unfold V size U cost poleGain cap P Q shadeGain discard S inn out den
  field_simp;ring
def adjust (p:Params) (hp:Range p):Test p where
  T:=H p
  flag:=1
  η:=poleGain p
  kernel:=cost p
  move y hy:=by rw [one_mul];exact rateH hp hy
  center:=by
    have hf:0<1-p.q:=by linarith only [hp.upper]
    have hk:0<1+p.q:=by linarith only [hp.lower]
    have hj:=hp.upper.ne
    have ha:=hp.apos
    unfold poleGain H inn den;field_simp;ring
  id y hy ha:=by
    rw [←Laurent hp hy ha,one_mul,show H p y=G p.q y*size p y from rfl]
    linear_combination size p y*U p y*powG (q:=p.q) hy
  cont y hy:=by unfold cost discard;fun_prop (disch:=positivity)
def hinge (p:Params):=ray p.q p.A*out p.q p.A/inn p.q p.A
def shadow (q μ y:ℝ):=shade q y-μ*discard q y
def full (p:Params) (μ y:ℝ):=plain p y+p.α*active p.q p.A y+p.β*shadow p.q μ y
theorem reg_full (p:Params) (μ y:ℝ) (hy:0<y):ContinuousAt (full p μ) y:=by
  have he:full p μ=fun v=>first p v-(μ*p.β)*discard p.q v:=by funext x;unfold full first shadow;ring
  rw [he]
  apply (reg_first p y hy).sub
  unfold discard;fun_prop (disch:=positivity)

end Chambers.Rock.Beacon
