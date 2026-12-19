import SurgeMove261
import SurgeArea261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
structure Cob (f:Coeff) (H:Plane→ℝ) : Type where
  B:Plane→ℝ
  smooth:Differentiable ℝ B
  rate:∀ (z:ℝ→Plane) t,HasDerivAt z (vel f (z t)) t →
    HasDerivAt (B ∘ z) (H (z t)+tr f (z t)*B (z t)) t
namespace Cob
variable {f:Coeff} {G H:Plane→ℝ}
def both (A:Cob f G) (B:Cob f H) (α β:ℝ):Cob f (fun z=>α*G z+β*H z):=by
  refine ⟨(fun z=>α*A.B z+β*B.B z),(A.smooth.const_mul α).add (B.smooth.const_mul β),?_⟩
  intro z t h
  convert ((A.rate z t h).const_mul α).add ((B.rate z t h).const_mul β) using 1 <;> first | rfl | ring
def matching (A:Cob f G) (he:∀z,G z=H z):Cob f H:=(funext he) ▸ A
theorem end_zero (A:Cob f H) (he:vel f m=0) (ht:tr f m≠0) (hh:H m=0):A.B m=0:=by
  have hu:HasDerivAt (fun _ :ℝ=>m) (vel f m) 0:=by rw [he];exact hasDerivAt_const _ _
  have hk:HasDerivAt (fun _ :ℝ=>A.B m) (H m+tr f m*A.B m) 0:=A.rate _ _ hu
  have hj:=hk.unique (hasDerivAt_const _ _)
  rw [hh,zero_add] at hj
  exact (mul_eq_zero.mp hj).resolve_left ht
end Cob
abbrev Eqv (q C:ℝ) (r:Slice) (G:Plane→ℝ):=Nonempty (Cob (F q C r) G)
theorem blend {G H W:Plane→ℝ} (hg:Eqv q C r G) (hh:Eqv q C r H) (α β:ℝ)
    (hw:∀z,α*G z+β*H z=W z):Eqv q C r W:=
  ⟨(hg.some.both hh.some α β).matching hw⟩
variable {z:ℝ→Plane} {t:ℝ}
theorem xrate (h:HasDerivAt z (vel (F q C r) (z t)) t):HasDerivAt (fun t=>(z t).1) (P q C r (z t)) t:=by
  rw [law] at h
  exact h.fst
theorem yrate (h:HasDerivAt z (vel (F q C r) (z t)) t):HasDerivAt (fun t=>(z t).2) (Q q r (z t)) t:=by
  rw [law] at h
  exact h.snd
def pole (q:ℝ) (r:Slice) (m:Plane):=(m.2-1)*(m.2-K r)-2*q*Q q r m
theorem pole_law (h:Area q C r):Q q r m=pole q r m+divg q r m*m.2:=by
  have ha:1+q*2≠0:=by linarith only [h.lo]
  have hb:1+2*q≠0:=by linarith only [h.lo]
  unfold pole Q divg clock;field_simp;ring
theorem basic (h:Area q C r):Eqv q C r (pole q r):=by
  refine ⟨Prod.snd,by fun_prop,?_⟩
  intro z t hz
  rw [trace,←pole_law h]
  exact yrate hz
theorem square (h:Area q C r):Eqv q C r (fun m=>m.2*(pole q r m+Q q r m)):=by
  refine ⟨(fun m=>m.2*m.2),by fun_prop,?_⟩
  intro z t hz
  have hy:=yrate hz
  rw [trace]
  convert hy.mul hy using 1 <;> first | rfl | rw [pole_law h];ring
end Chambers.Rock.Surge