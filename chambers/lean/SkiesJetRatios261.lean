import SkiesJetStack261

/-! The two normalized third derivatives are strictly increasing
up to the finite saddle, including at the barrier. -/
open Set
noncomputable section
namespace Chambers.Skies.Median.Jet
structure Table where
  A : ℝ
  B : ℝ
  v : ℝ
  p : ℝ
  h : ℝ
  gt : 1<B
  lt : B<A
  side : 0<v
  power : 0<p
  time : B≤h
namespace Table
variable (P:Table) {x y q:ℝ}
def g (q:ℝ) : Power := ⟨1,-(P.A+P.B),P.A*P.B,-q⟩
def j : Power := ⟨0,1,-P.h,-2*P.p-1⟩
def Q (q:ℝ) : Power := ⟨(q-2)*(q-1),-(q-1)*(q+1)*(P.A+P.B),(q+1)*(q+2)*P.A*P.B,2*P.p+1-q⟩
def K := (2*P.p+1)*(2*P.p+2)
def Z (x:ℝ) := (2*P.p+3)*P.h-2*P.p*x
def W (x:ℝ) := x^(-2*P.p-4)
theorem Kpos : 0<P.K := by have:=P.power;unfold K;positivity
theorem Zpos (hx:x≤P.B) : 0<P.Z x := by
  have he:=mul_le_mul_of_nonneg_left (hx.trans P.time) P.power.le
  unfold Z;linarith only [P.gt,P.time,he]
theorem Wpos (hx:0<x) : 0<P.W x := Real.rpow_pos_of_pos hx _
theorem g_eq (hx:0<x) : (P.g q).stack.j x= -q*(P.Q q).funOf x*P.W x := by
  rw [Power.high]
  have he:x^(-q-3)=x^(2*P.p+1-q)*x^(-2*P.p-4) := by
    rw [←Real.rpow_add hx];congr 1;ring
  unfold g Q Power.funOf W;dsimp
  rw [he];ring
theorem j_eq : P.j.stack.j x=P.K*P.Z x*P.W x := by
  rw [Power.high];unfold j Z K W;dsimp
  rw [show -2*P.p-1-3= -2*P.p-4 by ring];ring
theorem Qpos (hq:0<q) (hx:x∈Ioc 0 P.B) : 0<(P.Q q).funOf x := by
  apply mul_pos _ (Real.rpow_pos_of_pos hx.1 _)
  have hs:=sub_pos.mpr (hx.2.trans_lt P.lt)
  have ht:=sub_nonneg.mpr hx.2
  have:=hx.1
  calc
    _=6*x^2+3*(q+1)*(P.A-x+(P.B-x))*x+(q+1)*(q+2)*(P.A-x)*(P.B-x) := by unfold Q;ring
    _>0:=by positivity
theorem slope (hq:q=P.p ∨ q=P.p+1) (hx:x∈Ioc 0 P.B) :
    0<(P.Q q).next.funOf x := by
  apply mul_pos _ (Real.rpow_pos_of_pos hx.1 _)
  have hs:=sub_pos.mpr (hx.2.trans_lt P.lt)
  have ht:=sub_nonneg.mpr hx.2
  have:=hx.1
  have:=P.power
  rcases hq with rfl|rfl
  · calc
      _=12*x^2+2*(P.p+1)*(P.p+2)*(P.A-x+(P.B-x))*x+
        (P.p+1)^2*(P.p+2)*(P.A-x)*(P.B-x) := by unfold Q Power.next;ring
      _>0:=by positivity
  calc
    _=2*P.p*(P.p+2)*(P.A-x+(P.B-x))*x+
      P.p*(P.p+2)*(P.p+3)*(P.A-x)*(P.B-x) := by unfold Q Power.next;ring
    _>0:=by positivity

def R (x:ℝ) := P.p*(P.Q P.p).funOf x+P.v*(P.p+1)*(P.Q (P.p+1)).funOf x
theorem Rpos (hx:x∈Ioc 0 P.B) : 0<P.R x := by
  have ht:=P.power
  exact add_pos (mul_pos ht (P.Qpos ht hx)) (mul_pos (mul_pos P.side (by positivity)) (P.Qpos (by positivity) hx))
theorem Rgain (hx:0<x) (hy:y≤P.B) (ht:x<y) : P.R x<P.R y := by
  have he {q:ℝ} (hq:q=P.p ∨ q=P.p+1): (P.Q q).funOf x<(P.Q q).funOf y:=
    (P.Q q).diff.gain hx ht (fun z hz=>P.slope hq ⟨hx.trans hz.1,hz.2.le.trans hy⟩)
  have:=P.power
  exact add_lt_add (mul_lt_mul_of_pos_left (he (.inl rfl)) P.power)
    (mul_lt_mul_of_pos_left (he (.inr rfl)) (mul_pos P.side (by positivity)))
end Table
end Chambers.Skies.Median.Jet