import StrandRefAffineMotion261

/-! Variational pressure in physical time.
    The derivative of the positive time factor cancels
    in the determinant. Adapted from ChamberAffineMotion. -/
open Set Filter Topology
open ChamberAffineAct
open ChamberAffineSmall (H P)
open ChamberAffineMotion (X Y aux)
noncomputable section
namespace ChamberAffineSlow
variable {r K:ℝ}
structure Arc (r K : ℝ) where
  range : Range r
  z : ℝ → ℝ
  v : ℝ → ℝ
  w : ℝ → ℝ
  κ : ℝ → ℝ
  kp : ∀ t,0<κ t
  side : ∀ t, -r < z t ∧ z t < 1
  vp : ∀ t, 0 < v t
  wp : ∀ t, 0 < w t
  dx : ∀ t, HasDerivAt z (κ t*X r K (z t) (v t)) t
  dy : ∀ t, HasDerivAt v (κ t*Y r (z t) (v t)) t
  dw : ∀ t, HasDerivAt w (κ t*(G r (z t)-Pz r (z t))*w t) t

namespace Arc
variable (a : Arc r K)

def F (t : ℝ) := X r K (a.z t) (a.v t)
def V (t : ℝ) := Y r (a.z t) (a.v t)
def B (t : ℝ) := aux r K (a.z t) (a.v t)

structure Vary (m n : ℝ → ℝ) (t : ℝ) (s : ℝ) : Prop where
  dm : HasDerivAt m (a.κ t*(n t+Pz r (a.z t)*m t+Pr r (a.z t)-Kr r K)+s*a.F t) t
  dn : HasDerivAt n (a.κ t*(-(Gz r (a.z t)*m t+Gr r (a.z t))*a.v t-G r (a.z t)*n t)+s*a.V t) t

def residual (m n : ℝ → ℝ) (t : ℝ) :=
  a.w t*(m t*a.V t-n t*a.F t-a.B t)

def pressure (t : ℝ) := (a.κ t*a.w t)*a.v t*GE r (c r) (a.z t)

variable {m n : ℝ → ℝ} {t : ℝ}

theorem derivative {s:ℝ} (b : a.Vary m n t s) :
    HasDerivAt (a.residual m n) (a.pressure t) t := by
  have hz := (a.side t).1
  have dz := a.dx t
  have dv := a.dy t
  have dg := (dz_G hz).comp t dz
  have dp := (dz_P a.range hz).comp t dz
  have df := (dv.sub_const K).add dp
  have dr := (dz_Hr a.range.pos hz).comp t dz
  have dh := (dz_H a.range.pos hz).comp t dz
  have dt := (dr.add (dh.const_mul (c r))).add_const (s₀ r)
  have db := dv.mul ((df.const_mul (c r)).add dt)
  have du := (b.dm.mul (dg.neg.mul dv)).sub (b.dn.mul df)
  apply ((a.dw t).mul (du.sub db)).congr_deriv
  dsimp [Function.comp_def, pressure, Kr, GE, T, F,V,X,Y]
  ring


def vS (r K:ℝ):=K-P r 1
def f (t:ℝ):=1-a.z t
def g (t:ℝ):=vS r K-a.v t
def rate (t:ℝ):=G r (a.z t)-Pz r (a.z t)
def quotient (t:ℝ):=(P r (a.z t)-P r 1)/(a.z t-1)
def pole (t:ℝ):=a.z t*a.v t/(a.z t+r)

theorem forward (t:ℝ):a.F t= -a.g t-a.quotient t*a.f t:=by
  unfold F X g vS quotient f
  have hn: a.z t-1≠0:=(sub_neg.mpr (a.side t).2).ne
  field_simp;ring
theorem backward (t:ℝ):a.V t= -a.pole t*a.f t:=by unfold V Y pole f G;ring
theorem df (t:ℝ):HasDerivAt a.f (a.κ t*(a.g t+a.quotient t*a.f t)) t:=by
  refine ((a.dx t).const_sub 1).congr_deriv ?_
  change -(a.κ t*a.F t)=_
  rw [a.forward];ring
theorem dg (t:ℝ):HasDerivAt a.g (a.κ t*a.pole t*a.f t) t:=by
  refine ((a.dy t).const_sub _).congr_deriv ?_
  change -(a.κ t*a.V t)=_
  rw [a.backward];ring
theorem positive (t:ℝ):0<a.f t:=sub_pos.mpr (a.side t).2

structure Ray (l:Filter ℝ) (q:ℝ):Prop where
  wp:0<q
  vp:0<vS r K
  zr:Tendsto a.z l (𝓝 1)
  vr:Tendsto a.v l (𝓝 (vS r K))
  kr:Tendsto a.κ l (𝓝 q)

variable {l:Filter ℝ} {q:ℝ}
theorem limit_slope (e : a.Ray l q) {V : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivAt V d 1) :
    Tendsto (fun t => (V (a.z t)-V 1)/(a.z t-1)) l (𝓝 d) := by
  have hf : Tendsto a.z l (𝓝[≠] 1) := tendsto_nhdsWithin_iff.2
    ⟨e.zr, Filter.Eventually.of_forall (fun t => (a.side t).2.ne)⟩
  simpa only [Function.comp_def, slope_def_field] using hd.tendsto_slope.comp hf


theorem balance (e:a.Ray l q):Tendsto a.quotient l (𝓝 (Pz r 1)):=
  a.limit_slope e (dz_P a.range (by linarith only [a.range.pos]))
theorem speed (e:a.Ray l q):Tendsto a.pole l (𝓝 (vS r K/(1+r))):=by
  have ht:= (e.zr.mul e.vr).div (e.zr.add_const r) (add_pos one_pos a.range.pos).ne'
  rwa [one_mul] at ht
theorem trend (e:a.Ray l q):Tendsto a.rate l (𝓝 (-Pz r 1)):=by
  have hr:=a.range.pos
  have hz: -r<1:=by linarith
  have hc:ContinuousAt (Pz r) 1:=by unfold Pz ChamberHermite.S;fun_prop (disch:=positivity)
  have hd:=(((dz_G hz).continuousAt.tendsto.comp e.zr).sub (hc.tendsto.comp e.zr))
  rwa [show G r 1=0 by simp [G],zero_sub] at hd
end Arc
end ChamberAffineSlow
