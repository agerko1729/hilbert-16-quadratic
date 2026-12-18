import CrowdClear261

/-! The sign of the unoccupied mark. In forward time there
can be at most one nonpositive competitor (the strict node).
In the opposite time the tilt has a forced sign. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Offset (Raw)
variable {f g : Coeff} {m s : Plane} {M : Matrix2} {u : Plane} {p : Raw} {w : Binest.Data} {t : ℝ}

def Dark (f : Coeff) (m : Plane) : Prop := ∀ z v, z≠m → v≠m →
  vel f z=0 → vel f v=0 → 0<det f z → 0<det f v → tr f z≤0 → tr f v≤0 → z=v
theorem Dark.push (h : Dark f m) (k : Pushes M u f g) : Dark g (act M m+u) := by
  intro z v hn hv ha hb ht hd hu he
  obtain ⟨z,rfl⟩ := Wheel.surj_frame k z
  obtain ⟨v,rfl⟩ := Wheel.surj_frame k v
  rw [(k.eigenvalues z).1] at hu
  rw [(k.eigenvalues v).1] at he
  rw [(k.eigenvalues z).2] at ht
  rw [(k.eigenvalues v).2] at hd
  rw [h z v (fun e=>hn (by rw [e])) (fun e=>hv (by rw [e]))
    ((Wheel.frame_zeros k z).mp ha) ((Wheel.frame_zeros k v).mp hb) ht hd hu he]

theorem Roots.clear (h : Roots w) (ho : Oval (w.chart t)) (ha : Tests.At (w.F t) w.a)
    (hb : 0<tr (w.F t) w.b) : Clear (w.F t) w.a := by
  intro z he hz hf
  have := (h.focus_eq ho hz hf).resolve_left he
  subst z
  refine ⟨?_,h.low_bar ho hb (h.before ho ha) hf⟩
  intro hc
  exact h.unfed ho hb (h.before ho ha) (carries_iff.mpr
    (hc.showUp.resolve_left (fun he=>hb.ne' ((field_trace _ _).symm.trans he))))

theorem Roots.dark (h : Roots w) (ho : Oval (w.chart t)) (ha : Tests.At (w.F t) w.a)
    (hf : Dark (w.F t) w.a ∨ t≤0) : 0<tr (w.F t) w.b := by
  rcases hf with hf|hf
  · by_contra! hb
    have hba : w.b≠w.a := by intro e;exact h.sides.1.not_gt (e ▸ h.sides.2.1)
    have hya : w.y≠w.a := fun he=>(h.node ho).2.not_ge (he.symm ▸ (focal ha).le)
    have hy := h.node ho
    have he := hf _ _ hba hya (h.poles t).2.1 (h.poles t).2.2.2 (h.signs t).2.1 (h.signs t).2.2.2 hb hy.1.le
    exact h.sides.2.2.2.not_gt (he ▸ h.sides.2.1)
  rw [w.rateR h.B.ne']
  exact div_pos (sub_pos.mpr (hf.trans_lt h.right)) h.B

theorem formula_one (ho : Oval p) (hs : SimpleZeros p.make) (h₁ : p.g=1)
    (ha : Tests.At p.make m) (hy : 0<m.2) (hz : vel p.make s=0) (hd : det p.make s<0) (hu : 0<s.2) :
    ∃ w,Roots w ∧ w.chart p.B=p ∧ m=w.a ∧ s=w.x := by
  have hh : s≠m := fun he=>ha.det.not_gt (he ▸ hd)
  obtain ⟨n,hn,hN⟩ := ho.some_bot
  have hw : s.1<0 := neg_of_mul_neg_left (((rectangular p).xy hz).trans_lt (neg_neg_of_pos ho.offset)) hu.le
  obtain ⟨w,h,he⟩ := upper_pack ho hs h₁ ha.zero hy hN hn hz hh hw
  refine ⟨w,h,he,?_,?_⟩
  · exact h.top_eq (he.symm ▸ ho) (by rwa [Binest.Data.F,he]) hy
  have hk : vel (w.F p.B) s=0 := by rwa [Binest.Data.F,he]
  have hv : det (w.F p.B) s<0 := by rwa [Binest.Data.F,he]
  rcases h.all hk with rfl|he|rfl|rfl
  · exact ((h.signs _).1.not_gt hv).elim
  · exact he
  · exact ((h.signs _).2.1.not_gt hv).elim
  exact ((h.signs _).2.2.2.not_gt hv).elim

theorem raw_one (ho : Oval p) (hs : SimpleZeros p.make) (h₁ : p.g=1)
    (ha : Tests.At p.make m) (hy : 0<m.2) (hz : vel p.make s=0) (hd : det p.make s<0)
    (hu : 0<s.2) (hf : Dark p.make m ∨ p.B≤0) : Clear p.make m := by
  obtain ⟨w,h,he,rfl,_⟩ := formula_one ho hs h₁ ha hy hz hd hu
  let t := p.B
  change w.chart t=p at he
  rw [←he] at ho ha hf ⊢
  exact h.clear ho ha (h.dark ho ha hf)

end Chambers.Fence.Crowd
