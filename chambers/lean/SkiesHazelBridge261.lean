import SkiesHazelBulge261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Hazel
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)
open Larch (Bank Proper Sap Grove)

variable {m:Plane} {I J L R:ℝ}
open FourCycles
open FourCycles.Confinement (disk_return horiz)
open Vale (Core Under)

variable {b:ℝ}

open Sycamore (Twin Plot Banked Pass)
variable {g:ℝ→Params} {t s:ℝ} {n:ℝ→Plane}

variable {r u:ℝ}

variable {d:ℝ}

open Holly (Span Vessel Band Touch)
open Ash.March (matchAt)
open Bautin.Sky (Flight off dip res)
open Dune.Course (Lift)
open FourCycles.Variation (κ)
open Bautin.Sky.Press (stroke V levy)
variable {c:Params} {z:Data} {a:ℝ}

def bare (z:Data):Base:=(z.1,z.2.2)
def sweep (p:Params) (s:ℝ):Data:= (-(V p).1,s,-(V p).2.1-2*p.A*s,-(V p).2.2+p.A^2*s)
def coeffE (a:ℝ) (p:Params) (z:Data):=z.2.2.1-stroke p (bare z)*(V p).2.1+2*a*z.2.1
def coeffJ (a:ℝ) (p:Params) (z:Data):=z.2.2.2-stroke p (bare z)*(V p).2.2-a^2*z.2.1
def leak (p:Params) (b:ℝ) (z:Data):= |stroke p (bare z)*κ p|/b
def pushes (p:Params) (z:Data):=∀u:Flight p,∃l:Lift u,∃r>0,∀y,0<y→
    r*(1+y+y^2)≤l.act (bare z) y+z.2.1*y^2

theorem loss (u:Flight p) (hb:0<b) (hy:0<y) (hs:b≤Rowan.S u y):
    -leak p b z≤stroke p (bare z)*levy p (u.tangent y) y:=by
  have h:=u.run_pos hy
  have ht:b*(1+y)^2≤Flight.run p (u.tangent y) y:=(le_div_iff₀ (by positivity)).mp hs
  have he:|stroke p (bare z)*levy p (u.tangent y) y|≤leak p b z:=by
    unfold levy leak
    rw [←mul_div_assoc,abs_div,abs_of_pos h,←mul_assoc,←mul_assoc,abs_mul,abs_mul,abs_of_pos hy,abs_of_pos (add_pos zero_lt_one hy),div_le_div_iff₀ h hb]
    have hh:b*(y*(1+y))≤Flight.run p (u.tangent y) y:=by linarith only [ht,mul_pos hb (add_pos zero_lt_one hy)]
    linarith only [mul_le_mul_of_nonneg_left hh (abs_nonneg (stroke p (bare z)*κ p))]
  exact (abs_le.mp he).1
theorem bridge (h:Span p) (ha:0<a) (hb:0<b) (hr:0<r) (hk:0<z.2.1)
    (hg:∀u:Flight p,∀y,0<y→b≤Rowan.S u y∧r*(1+y+y^2)≤(y-a)^2+s*Poplar.amount u a y)
    (he: -(z.2.1*r/2)<coeffE a p z) (hj: -(z.2.1*r/2)<coeffJ a p z-leak p b z):pushes p z:=by
  intro u
  let t:=stroke p (bare z)
  let l:=Yew.addscaled (Juniper.rim u h) (Poplar.cushion u ha) t (z.2.1*s)
  refine ⟨l,z.2.1*r/2,by positivity,fun y hy=>?_⟩
  have hw:l.act (bare z) y+z.2.1*y^2=t*levy p (u.tangent y) y+coeffE a p z*y+coeffJ a p z+
      z.2.1*((y-a)^2+s*Poplar.amount u a y):=by
    have hu:=Juniper.edit_rate u h (bare z) hy
    have hf:=Poplar.bill u ha hy
    simp only [l,t,coeffE,coeffJ,Lift.act,Dune.Course.signal,Yew.addscaled,Juniper.rim,
      Bautin.Sky.Pull.RV,Bautin.Sky.Pull.QV,Prod.fst_zero,Prod.snd_zero,zero_mul,mul_zero,zero_add,add_zero,sub_zero,zero_div,bare] at hf hu ⊢
    linear_combination hu + z.2.1*s*hf
  rw [hw]
  have hh:=hg u y hy
  dsimp only [t]
  linarith only [loss (z:=z) u hb hy hh.1,mul_le_mul_of_nonneg_left hh.2 hk.le,mul_lt_mul_of_pos_right he hy,hj,
    mul_nonneg (mul_nonneg hk.le hr.le) (sq_nonneg y)]
end Chambers.Skies.Median.Haven.Hazel