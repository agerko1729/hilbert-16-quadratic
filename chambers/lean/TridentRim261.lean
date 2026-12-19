import RimHyperbola261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Trident.Edge
open Wheel
open Wheel.Hyperbola (vertical axes)
variable {f:Coeff} {K:Set Plane} {m d e:ℝ}

structure Boundary (f:Coeff) (K:Set Plane) (m:ℝ) :Prop extends Guard f K where
  pos:0<m
  speed:∀ x,(vel f x).2=x.1*(m+x.2)
namespace Boundary
variable (h:Boundary f K m) (u:d^2=1)
def R (e t:ℝ):=(vertical d u).radius h.toGuard (-d*e*t)
def P (e t:ℝ):Plane:=(vertical d u).boundary h.toGuard (-d*e*t)
theorem cont (e:ℝ):Continuous (h.R u e):=((vertical d u).continuous_radius h.toGuard).comp (continuous_const.mul continuous_id)
theorem rp (e t:ℝ):0<h.R u e t:=(vertical d u).pos _ _
theorem mem (e t:ℝ):h.P u e t∈rim K:=(vertical d u).mem _ _
theorem value (e t:ℝ):h.P u e t=(e*t*h.R u e t,d*h.R u e t):=by
  let B:=vertical d u
  have hv:=B.point_frame (-d*e*t) (h.R u e t)
  have hu:=axes u (h.P u e t)
  change Affine.act B.N (h.P u e t)=_ at hv
  have ha:B.X (h.P u e t)=h.R u e t:=congrArg Prod.fst hv
  have hb:B.Y (h.P u e t)=h.R u e t*(-d*e*t):=congrArg Prod.snd hv
  rw [hu.1] at ha
  rw [hu.2] at hb
  apply Prod.ext
  · apply mul_left_cancel₀ (show d≠0 by intro hn;simp [hn] at u)
    dsimp only;linarith only [hb]
  dsimp only
  linear_combination d*ha-(h.P u e t).2*u
theorem rate (he:e^2=1) {t:ℝ} (ht:0<t) (hm:0<m+d*h.R u e t):deriv (h.R u e) t<0:=by
  have he':e≠0:=by intro hn;simp [hn] at he
  let b:=h.P u e t
  have hv:(vel f b).2=e*t*h.R u e t*(m+d*h.R u e t):=by rw [h.speed];unfold b;rw [h.value]
  have ha:=h.rp u e t
  have hz:vel f b≠0:=by
    intro hn;rw [hn] at hv
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero he' ht.ne') ha.ne') hm.ne') hv.symm
  obtain ⟨k,hk,hd⟩:=(vertical d u).rim_rate h.toGuard (r:= -d*e*t) hz
  have hd':HasDerivAt (h.R u e) (k*(vertical d u).X (vel f b)*(-d*e*1)) t:=
    hd.comp t ((hasDerivAt_id' t).const_mul (-d*e))
  rw [hd'.deriv,(axes u _).1,hv]
  have hi:k*(d*(e*t*h.R u e t*(m+d*h.R u e t)))*(-d*e*1)=
      -(k*t*h.R u e t*(m+d*h.R u e t)):=by
    calc
      _ = -(k*t*h.R u e t*(m+d*h.R u e t))*d^2*e^2:=by ring
      _ = _:=by rw [u,he,mul_one,mul_one]
  rw [hi];exact neg_neg_of_pos (by positivity)
end Boundary
end Chambers.Trident.Edge