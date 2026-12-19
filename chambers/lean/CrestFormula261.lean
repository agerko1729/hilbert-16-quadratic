import CrestShade261
import CrestBonus261
import CrestScore261
import CrestPin261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Crest
open FourCycles (Params Loop)
open Ascend.Basin (Area Patch code form)
open Chambers.Affine
variable {p:Params} {s z:Plane} {L:Loop p.field} {M:ℝ}
open Wheel Strand.March
variable {f:Coeff} {x:Plane} {G:Set Plane} {r:ℝ}
open Ascend.Basin.Turn
open FourCycles (Surrounds launch)
open FourCycles.One.Stable (Cross)
open ChamberFlightRadius (euclid diameterPair)
variable {m:Plane} {J:ℝ}
open scoped ContDiff
variable {k:Coeff}
namespace Transfer
variable {U:Plane→ℝ} {α:ℝ}
variable {W:Plane→ℝ}
variable {b:ℝ→ℝ}

structure Formula (p:Params) (m s:Plane) (k:Coeff) (U:Plane→ℝ) (b:ℝ→ℝ):Prop where
  bottom:U (s-m)=0
  smooth:∀z:Plane,0<(z+m).2 → ContDiffAt ℝ 2 U z
  pulse:∀z:Plane,0<(z+m).2 → fee (central p m) k U z=b (z+m).2
  endpt:b s.2=0
  fall:deriv b s.2<0
  value:∀y,0<y → y<s.2 → 0<b y ∨ (b y=0 ∧ y=m.2)
  fine:∀y,0<y → ContDiffAt ℝ 2 b y

def light (m s:Plane) (b:ℝ→ℝ) (x:Plane):=shade b s.2 (x+m).2
def glow (p:Params) (m s:Plane):=gain (central p m) (s.2-m.2) 0
def note (p:Params) (m s:Plane):=noise (central p m) (s.2-m.2) 0
theorem lit (hy:0<m.2) (hs:m.2<s.2) (hn:x≠0) (he:(x+m).2=m.2):0<glow p m s x:=by
  have hz:x.2=0:=by simpa using he
  have hx:x.1≠0:=fun e=>hn (Prod.ext e hz)
  have hv:(vel (central p m) x).2=x.1*m.2:=by simp [vel,hom,Ascend.Basin.Turn.central,hz];ring
  simp only [glow,gain,hz,hv,sub_zero,mul_zero,zero_mul,add_zero]
  exact mul_pos (sub_pos.mpr hs) (sq_pos_of_ne_zero (mul_ne_zero hx hy.ne'))
namespace Formula
variable (h:Formula p m s k U b)
include h
theorem cont (hy:0<s.2) (hx:0<(x+m).2):ContinuousAt (light m s b) x:=
  (shade_cont (h.fine _ hx) (h.fine _ hy)).comp_of_eq (continuousAt_id.add continuousAt_const).snd rfl
theorem bright (hy:0<m.2) (hs:m.2<s.2) (hx:0<(x+m).2) (hu:(x+m).2≤s.2) (hn:x≠0):
    0≤light m s b x ∧ (light m s b x=0 → 0<glow p m s x):=by
  have hp:0<light m s b x ∨ light m s b x=0 ∧ (x+m).2=m.2:=by
    rcases hu.eq_or_lt with hu|hu
    · left;rw [light,hu];exact shade_head h.fall
    rcases h.value _ hx hu with hv|⟨hv,hr⟩
    · exact .inl (shade_body h.endpt hu hv)
    right
    rw [unshade h.endpt _] at hv
    exact ⟨(mul_eq_zero.mp hv).resolve_left (sub_pos.mpr hu).ne',hr⟩
  rcases hp with hp|⟨hp,hr⟩
  · exact ⟨hp.le,fun h=>(hp.ne' h).elim⟩
  exact ⟨hp.ge,fun _=>lit hy hs hn hr⟩
theorem bill (hx:0<(x+m).2) (t:ℝ):
    fee (central p m) k (fun z=>U z+t*note p m s z) x=high m s x*(light m s b x+t*glow p m s x):=by
  have ha:ContDiff ℝ 2 (note p m s):=noise_reg ..
  have he:=h.pulse x hx
  rw [fee,unshade h.endpt] at he
  rw [fee,op_sum ((h.smooth x hx).differentiableAt (by norm_num))
    (ha.contDiffAt.differentiableAt (by norm_num)),note,gain_eq,←add_assoc,he]
  unfold high light glow
  simp only [Prod.snd_add];ring
end Formula
end Transfer
end Chambers.Crest