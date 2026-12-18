import CrowdFold261
import ForceMove261
import CleanMove261

/-! Excluding all events off the marked nest; the statement
pulls back under affine conjugacy and time reversal. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Offset (Raw)
variable {f g : Coeff} {m : Plane} {M : Matrix2} {u : Plane}
def Clear (f : Coeff) (m : Plane) : Prop := ∀ z, z≠m → vel f z=0 →
  tr f z ^ 2<4*det f z → ¬Tests.At f z ∧ Wheel.Safe f z

theorem Clear.pull (k : Pushes M u f g) (h : Clear g (act M m+u)) : Clear f m := by
  intro z hn hz hf
  obtain ⟨ht,hd⟩ := k.eigenvalues z
  obtain ⟨ha,hb⟩ := h _ (k.conjugacy.map.injective.ne hn)
    (show vel g (act M z+u)=0 by rw [k.forward,hz,act_zero]) (by
      change tr g (act M z+u)^2<4*det g (act M z+u)
      rwa [ht,hd])
  exact ⟨fun h=>ha (h.push k),Wheel.Safe.pull k hb⟩
theorem Clear.rev (h : Clear (-f) m) : Clear f m := by
  intro z hn hz hf
  obtain ⟨ha,hb⟩ := h z hn (by rw [Node.neg_vel,hz,neg_zero]) (by rwa [Node.neg_det,Node.neg_tr,neg_sq])
  exact ⟨fun ha'=>ha ha'.rev,hb.rev⟩

theorem Clear.alone (h : Clear f m) : Alone f m := by
  intro G hG
  obtain ⟨q,⟨hz,hd⟩,hh,_⟩ := FourCycles.periodic_orbit_mark hG
  rw [field_eval] at hz
  rw [field_trace,field_det] at hd
  by_cases he : q=m
  · exact he ▸ hh
  exact ((h _ he hz hd).1 ⟨hz,by linarith only [hd,sq_nonneg (tr f q)],.inr ⟨G,hG,hh⟩⟩).elim

theorem Clear.weak (h : Clear f m) {z : Plane} (hz : vel f z=0) (hd : 0<det f z) (ht : tr f z=0) : z=m := by
  by_contra he
  exact (h z he hz (by rw [ht];linarith only [hd])).1 ⟨hz,hd,.inl ((field_trace _ _).trans ht)⟩

theorem Clear.finite (h : Clear f m) (hs : SimpleZeros f) (ht : tr f m≠0) : ¬badFinite f := by
  rintro ⟨z,hz,hd|⟨hd,he⟩⟩
  · exact hs z hz hd
  exact ht (h.weak hz hd he ▸ he)

theorem Clear.free (h : Clear f m) (hi : ¬badInfinity f) (ha : angularTag f=1) (hs : SimpleZeros f)
    (hu : Full f) (hz : vel f m=0) (hd : 0<det f m) (hm : Wheel.Safe f m) : ¬circuit f := by
  intro hc
  obtain ⟨N⟩ := network_of_circuit hc
  have hh : N.Interior := by
    by_contra he
    obtain ⟨a,b,_,hh,_⟩ := N.polar_zeros hi hs ha he
    exact hu a b (fun z hz=>by change z∈zeros f at hz;rwa [hh] at hz)
  obtain ⟨u,K,hu,hf,hk,hj⟩ := Wheel.anchored_network hh hs hi hz hd
  rw [Node.Focus,trace_jac,determinant_jac] at hf
  by_cases he : u=m
  · exact hm K (he ▸ hk) hj
  exact (h _ he hu hf).2 K hk hj

def Check (f : Coeff) (m : Plane) := tr f m≠0 → Tests.Robust f m → Tests.Clean (field f) m
theorem Check.pull (k : Pushes M u f g) (h : Check g (act M m+u)) : Check f m :=
  fun ht hr=>Tests.Clean.unpush k (h ((k.eigenvalues _).1.trans_ne ht) (hr.push k))
theorem Check.rev (h : Check (-f) m) : Check f m := by
  intro ht hr
  apply Tests.Clean.unscale (by norm_num : (-1:ℝ)≠0)
  rw [neg_one_smul]
  exact h (by rw [Node.neg_tr];exact neg_ne_zero.mpr ht) (by simpa using hr.scale (by norm_num : (-1:ℝ)≠0))

theorem Clear.regular (h : Clear f m) (k : Check f m) (hs : SimpleZeros f) (hi : ¬badInfinity f)
    (ht : tr f m≠0) (hc : ¬circuit f) (hr : Tests.Forced f m) : f∈U := by
  have hd := h.finite hs ht
  have hn := (k ht (hr.robust hd hi hc h.alone)).no_neutral h.alone
  exact (regular_iff _).mpr (fun he=>he.elim hd (fun he=>he.elim hi (fun he=>he.elim hn hc)))
end Chambers.Fence.Crowd
