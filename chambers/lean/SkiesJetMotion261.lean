import SkiesJetFourth261
open Set
noncomputable section
namespace Chambers.Skies.Median.Jet.Table
variable (P:Table)
def pi (x:ℝ):=(x-1)*P.G x
def deltaV:=2*P.tau*P.V-2*P.t+2*P.s*P.M
def deltaS:=2*P.tau*P.S-3*P.u-2*(1+P.p)*P.t
def deltaT:=2*P.tau*P.T-4*P.eta-(3+2*P.p)*P.u
def gdot (x:ℝ):=P.deltaV+P.deltaS*(x-1)+P.deltaT*(x-1)^2
def pdot (x:ℝ):=(x-1)*P.gdot x
theorem velocity (x:ℝ) : P.pdot x=2*P.tau*P.pi x-x*P.slope4 x-2*P.p*P.poly4 x:=by
  have he:=P.G_eq (x-1)
  rw [show 1+(x-1)=x by ring] at he
  rw [pi,he]
  unfold pdot gdot deltaV deltaS deltaT slope4 poly4 tau s;ring

def Bump := 2*P.eta-P.p*(P.p+1)
def hdot:=P.tau*P.H+P.Bump
def Aligned := (1+P.p)*P.T+(3+2*P.p)*P.H = -2
theorem inner : P.H*P.deltaV=(2*P.tau*P.H+P.Bump)*P.V := by
  unfold deltaV Bump t n f;field_simp [P.Hpos.ne'];ring
theorem aligned (he:P.Aligned) : (1+P.p)*P.deltaT+(3+2*P.p)*P.hdot=0 := by
  unfold Aligned deltaT hdot Bump tau u at *
  linear_combination P.eta*he
theorem outer (ht:P.h<P.A) : P.h*P.pdot 0=2*P.hdot*P.pi 0:=by
  have he:=P.division ht 0
  rw [P.velocity]
  unfold hdot H Bump tau roof poly pi at *
  linear_combination 2*P.p*he

def da:= -P.gdot P.A/((P.a-P.b)*(P.a+P.c))
def db:=P.gdot P.B/((P.a-P.b)*(P.b+P.c))
def dc:=P.gdot (-P.v)/((P.a+P.c)*(P.b+P.c))
theorem xab : 0<P.a-P.b:=by unfold a b;linarith only [P.lt]
theorem xac : 0<P.a+P.c:=add_pos P.apos P.cpos
theorem xbc : 0<P.b+P.c:=add_pos P.bpos P.cpos
theorem changes :
    P.da*P.b*P.c+P.a*P.db*P.c+P.a*P.b*P.dc=P.deltaV ∧
    P.da*(P.b-P.c)+P.db*(P.a-P.c)-(P.a+P.b)*P.dc=P.deltaS ∧
    P.dc-P.da-P.db=P.deltaT:=by
  unfold da db dc gdot
  rw [show P.A-1=P.a from rfl,show P.B-1=P.b from rfl,show -P.v-1= -P.c by unfold c;ring]
  refine ⟨?_,?_,?_⟩ <;> field_simp [P.xab.ne',P.xac.ne',P.xbc.ne'] <;> ring

def L:= -P.H*(P.S/P.V+P.p)-1
def Ldot:= -P.hdot*(P.S/P.V+P.p)-P.H*(P.deltaS*P.V-P.S*P.deltaV)/P.V^2
theorem third : P.full.h 1/2+P.full.j 1/6=
    1-P.p*P.T+P.f*P.S-P.f*(P.p+2)/3*P.V-(P.s+2*P.s*(P.p+1)*P.H/3)*P.M :=by
  unfold full part blend g j Power.stack Power.next Power.funOf V S T f s a b c H
  dsimp;simp only [Real.one_rpow];ring
theorem normalized (ht:P.h<P.A) :
    P.V*(P.Ldot-(P.tau+3*P.Bump/(2*P.H))*P.L) = -P.full.j 1/2:=by
  have he:=P.cancel ht
  have hi:=P.third
  have hj : 3*P.H*P.u+P.full.j 1/2=3*(P.f-P.eta)*P.S+3*P.t-P.f*(P.p+2)*P.V-
      (3*P.s+2*P.s*(P.p+1)*P.H)*P.M:=by
    unfold error3 at he
    linear_combination 3*hi+3*he
  have hl : P.V*(P.Ldot-(P.tau+3*P.Bump/(2*P.H))*P.L) =
    3*P.H*P.u+2*(1+P.p)*P.H*P.t+
    (P.tau+3*P.Bump/(2*P.H)+P.Bump*P.p/2)*P.V+3*P.Bump*P.S/2:=by
    rw [Ldot,L,hdot,deltaS,show P.deltaV=(2*P.tau*P.H+P.Bump)*P.V/P.H from
      (eq_div_iff P.Hpos.ne').mpr (by rw [mul_comm];exact P.inner)]
    field_simp [P.Vpos.ne',P.Hpos.ne'];ring
  rw [hl]
  have hm : 2*(1+P.p)*P.H*P.t+(P.tau+3*P.Bump/(2*P.H)+P.Bump*P.p/2)*P.V+3*P.Bump*P.S/2=
    -(3*(P.f-P.eta)*P.S+3*P.t-P.f*(P.p+2)*P.V-(3*P.s+2*P.s*(P.p+1)*P.H)*P.M):=by
    unfold t tau Bump n f;field_simp [P.Hpos.ne'];ring
  linear_combination hm+hj
end Chambers.Skies.Median.Jet.Table