import ReefRecruit261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane}
abbrev Slice:=ℝ×ℝ×ℝ
def clock (q:ℝ):=1/(1+2*q)
def lift (q:ℝ):=(1+q)/(1+2*q)^2
def L (q C:ℝ):=(1-q)*C+q*lift q
def K (r:Slice):=r.1
def a (r:Slice):=r.2.1
def b (r:Slice):=r.2.2
def cost (r:Slice):=a r*(K r-1)^4
def e (q C:ℝ) (r:Slice):=b r-a r-(1+K r)*(C+lift q)
def j (q C:ℝ) (r:Slice):=K r*(C+a r)+(1+K r+(K r)^2)*lift q-b r
def chart (q C:ℝ) (r:Slice):DoubleParams:=⟨q,C,K r,e q C r,j q C r⟩
def F (q C:ℝ) (r:Slice):Coeff:=(pos (chart q C r)).make
def data (p:DoubleParams):Slice:=(p.K,p.U,-p.V)
variable {r:Slice}
theorem R (p:DoubleParams) (y:ℝ):p.R y=
    p.q*(-p.K*clock p.q/y)^2+(1+p.K-y)*(-p.K*clock p.q/y)+p.C*y^2+p.e*y+p.j:=by
  simp [DoubleParams.R,FourCycles.Perko.Chart.R,FourCycles.Perko.Chart.field,DoubleParams.chart,FourCycles.Poly.eval,clock];ring
theorem profit (p:DoubleParams):p.L=L p.q p.C:=by unfold DoubleParams.L L lift;ring
theorem initial (hq: -(1/2)<p.q):p.R 1= -p.K^2*lift p.q+p.C+p.e+p.j:=by
  rw [R]
  have ha:1+p.q*2≠0:=by linarith only [hq]
  unfold clock lift;field_simp;ring
theorem finalValue (hq: -(1/2)<p.q) (hk:1<p.K):p.R p.K= -lift p.q+p.C*p.K^2+p.e*p.K+p.j:=by
  rw [R]
  have ha:1+p.q*2≠0:=by linarith only [hq]
  unfold clock lift;field_simp;ring
theorem decode (hq: -(1/2)<p.q) (hk:1<p.K):chart p.q p.C (data p)=p:=by
  have hs:=sub_pos.mpr hk
  have he:e p.q p.C (data p)=p.e:=by
    unfold e a b K data DoubleParams.U DoubleParams.V
    rw [initial hq,finalValue hq hk]
    dsimp;field_simp;ring
  have hj:j p.q p.C (data p)=p.j:=by
    unfold j a b K data DoubleParams.U DoubleParams.V
    rw [initial hq,finalValue hq hk]
    dsimp;field_simp;ring
  unfold chart;rw [he,hj];rfl
theorem encode (hq: -(1/2)<q) (hk:1<K r):data (chart q C r)=r:=by
  let p:=chart q C r
  have hs:=sub_pos.mpr hk
  have hu:p.U=a r:=by
    rw [DoubleParams.U,initial (p:=p) hq]
    change (-(K r)^2*lift q+C+e q C r+j q C r)/(K r-1)=_
    unfold e j;field_simp;ring
  have hv: -p.V=b r:=by
    rw [DoubleParams.V,finalValue (p:=p) hq hk]
    change -(-(-lift q+C*(K r)^2+e q C r*K r+j q C r)/(K r-1))=_
    unfold e j;field_simp;ring
  change (K r,p.U,-p.V)=r
  rw [hu,hv];rfl
theorem flow (q C:ℝ) (r:Slice):F q C r=![j q C r,1+K r,e q C r,q,-1,C,K r*clock q,0,0,0,1,0]:=by
  rw [clock,mul_one_div];rfl
theorem cont (q C:ℝ) (r:Slice):AnalyticAt ℝ (F q C) r:=by
  apply ContDiffAt.analyticAt
  apply contDiffAt_pi.mpr
  intro i
  simp_rw [flow]
  fin_cases i <;> simp [j,e,a,b,K] <;> fun_prop
end Chambers.Rock.Surge