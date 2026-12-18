import DuplexCeiling261
import DuplexNominal261
import DuplexRecover261

/-! The entire normalized large-intercept locus belongs to
the two-equilibrium simultaneous-Hopf component. -/
open Set
noncomputable section
namespace Chambers.Fence.Two
open FourCycles (Params)
open Chambers.Fence.Fact
open Dual.Tied (Access)
variable {u : Shape} {b : ℝ} {p v : Params}
abbrev Reached (p : Params) := Dual.Tied.Access (reflect (model p)) (2,-1,-2)
theorem Reached.pre (hp : Reached p) (hv : JoinedIn U (model v) (model p)) : Reached v :=
  hp.prepend (Affine.orient_joined (false,true) hv)
theorem Active.normal (h : Active u b) (hf : u.F b∈U) :
    ∃p,Hub p ∧ p.q=u.q ∧ JoinedIn U (u.F b) (model p) := by
  obtain ⟨w⟩ := Tests.roots (p:=u.curve b)
    (mul_pos (mul_pos h.clear (show 0<1+2*u.q by linarith only [h.lo])) zero_lt_one)
  exact ⟨w.params,normalized h.ends h.clear h.tm h.tn w,rfl,from_model w h.clear hf⟩

theorem OpenBay.access (h : OpenBay p) : Reached p := by
  have ha := on (b:=2) (by norm_num)
  have ho : seed.q≤1/3 := by norm_num [seed]
  obtain ⟨v,hv,hq,hj⟩ := ha.normal (ha.low ho)
  have hl : v.q≤1/3 := hq.trans_le ho
  have he : OpenBay v := ⟨hv,.inl hl,.inl hl⟩
  exact origin.prepend (Affine.orient_joined (false,true) ((h.link he).trans hj.symm))

theorem Bay.above (h : Bay p) {j : ℝ} (hj : roof p≤j) : Reached (rise p j) :=
  (h.ready hj).access

theorem flip_diff (h : Bay p) : diff p.flipped= -diff p/p.A := by
  unfold diff
  rw [p.flipped_R h.A.ne',p.flipped_R h.A.ne']
  have hj : -p.A*p.flipped.A= -1 := by unfold Params.flipped;field_simp [h.A.ne']
  rw [hj,neg_mul_neg,mul_one]
  change (_- _)/(1+1/p.A)=_
  have ha : 1+p.A≠0 := by linarith only [h.A]
  have hb : p.A+1≠0 := by linarith only [h.A]
  field_simp [h.A.ne'];ring

theorem Hub.balanced (h : Hub p) (he : diff p=0) : Reached p := by
  have hp : Clear p := .inr (.inl he.le)
  have hq : Clear p.flipped := .inr (.inl (by rw [flip_diff h.toBay,he,neg_zero,zero_div]))
  exact (OpenBay.mk h hp hq).access
end Chambers.Fence.Two
