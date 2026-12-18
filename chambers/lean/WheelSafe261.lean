import WheelObstruction261
open Set Function
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f g : Coeff} {p u : Plane} {M : Matrix2} {K : Set Plane}

theorem Separate.transport (he : Separate f K) (e : FourCycles.Conjugacy (field f) (field g)) :
    Separate g (e.map '' K) := by
  intro G hG
  have hm := he _ (e.symm.periodic hG)
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ hu
  exact Set.disjoint_left.mp hm hx ⟨_,hu,e.map.symm_apply_apply x⟩

def Safe (f : Coeff) (p : Plane) := ∀ K, Anchored f p K → Separate f K → False

theorem Safe.pull (h : Pushes M u f g) (hr : Safe g (act M p+u)) : Safe f p :=
  fun _ hk he => hr _ (hk.push h) (he.transport h.conjugacy)

theorem Safe.rev (he : Safe (-f) p) : Safe f p := by
  intro K hK hs
  have hm := hs.transport (clockChange f (-1) (by norm_num))
  change Separate ((-1:ℝ) • f) (id '' K) at hm
  rw [neg_one_smul,image_id] at hm
  exact he _ hK.neg hm

theorem simple_push (h : Pushes M u f g) (hs : SimpleZeros f) : SimpleZeros g := by
  intro z hz
  obtain ⟨x,rfl⟩ := h.conjugacy.map.surjective z
  change det g (act M x+u) ≠ 0
  rw [(h.eigenvalues x).2]
  exact hs _ ((frame_zeros h x).mp hz)

theorem simple_rev (hs : SimpleZeros f) : SimpleZeros (-f) := by
  intro z hz
  rw [Node.neg_det]
  apply hs
  simpa [Node.neg_vel] using hz

theorem present_push (h : Pushes M u f g) (hp : Tests.Present (field f) p) :
    Tests.Present (field g) (act M p+u) := by
  apply hp.map h.conjugacy
  rw [field_trace,field_trace]
  change tr g (act M p+u)=1*tr f p
  simpa using (h.eigenvalues p).1

theorem present_rev (hp : Tests.Present (field f) p) : Tests.Present (field (-f)) p := by
  let h := clockChange f (-1) (by norm_num)
  have he : (field ((-1:ℝ) • f)).trace (h.map p) = h.scale*(field f).trace p := by
    rw [field_trace,field_trace]
    change tr ((-1:ℝ) • f) p = -1*tr f p
    rw [neg_one_smul,Node.neg_tr,neg_one_mul]
  have hu := hp.map h he
  change Tests.Present (field ((-1:ℝ) • f)) p at hu
  rwa [neg_one_smul] at hu

end Chambers.Wheel
