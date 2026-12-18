import CrowdSeat261

/-! Endpoint reductions under a strict comparison on
the lone-weak sheet. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Dual.Tied (wall)
variable {w : Binest.Data} {d : ℝ}

theorem Roots.lowerB (h : Roots w) (adv : Advance) (hc : Seated w) (ht : 0<surplus w)
    (hd : d∈Ioc 0 w.B) (hz : destB w≤d) :
    Seated (Crowd.closer w d) ∧ JoinedIn wall (seat w) (seat (Crowd.closer w d)) := by
  let L := Crowd.closer w
  have hL (s : ℝ) (hs : s∈Icc d w.B) : Seated (L s) := by
    have hv : 0≤surplus (L s) := by rw [h.detuneB];exact mul_nonneg (add_pos zero_lt_one h.lo).le (sub_nonneg.mpr (hz.trans hs.1))
    have hu : s∈Ioc 0 w.B := ⟨hd.1.trans_le hs.1,hs.2⟩
    rcases hv.eq_or_lt with he|he
    · exact ((h.closer hu.1).zero (h.ovalB hc.toOval hu) he.symm).toBoth
    exact adv w h hc ht s hu he
  have hcont : ContinuousOn (fun s=>seat (L s)) (Icc d w.B) := by
    intro s hs
    have hn := (hd.1.trans_le hs.1).ne'
    unfold seat C Binest.Data.F Binest.Data.chart Binest.Data.C Binest.Data.D Binest.Data.E Binest.Data.J
      Binest.Data.right Binest.Data.half Binest.Data.rise Binest.Data.fall Binest.Data.P
      Binest.Data.b Binest.Data.a L Crowd.closer Offset.Raw.make Chart.pt
    dsimp only; fun_prop
  exact ⟨hL _ (left_mem_Icc.mpr hd.2),seat_path hd.2 hL hcont⟩

theorem makes_hook (adv : Advance) : Hook := by
  intro w h hc ht
  have hs : 0<surplus w := pos_of_mul_pos_right (gap_eq w ▸ sub_pos.mpr ht) (add_pos h.A h.B).le
  have hz := h.detuneB w.B
  rw [fixedB] at hz
  have hr := sub_pos.mp (pos_of_mul_pos_right (hz ▸ hs) (add_pos zero_lt_one h.lo).le)
  rcases lt_or_ge 0 (destB w) with hh|hh
  · obtain ⟨hv,hj⟩ := h.lowerB adv hc hs ⟨hh,hr.le⟩ le_rfl
    have he := (h.closer hh).zero hv.toOval (by rw [h.detuneB,sub_self,mul_zero])
    exact he.access.trans hj
  let d := min w.B (min (w.A/2) (w.A^2/(2*(w.X-w.Y))))
  have hp : 0<2*(w.X-w.Y) := by linarith only [h.X,h.Y]
  have hpos : 0<d := lt_min h.B (lt_min (half_pos h.A) (div_pos (sq_pos_of_pos h.A) hp))
  have hle : d≤w.B := min_le_left _ _
  have hd' : d≤w.A/2 ∧ d≤w.A^2/(2*(w.X-w.Y)) := le_min_iff.mp (min_le_right _ _)
  have ht' : 0<surplus (closer w d) := by
    rw [h.detuneB];exact mul_pos (add_pos zero_lt_one h.lo) (sub_pos.mpr (hh.trans_lt hpos))
  obtain ⟨hv,hj⟩ := h.lowerB adv hc hs ⟨hpos,hle⟩ (hh.trans hpos.le)
  have hu : 2*d*(w.X-w.Y)≤w.A^2 := by linarith only [(le_div_iff₀ hp).mp hd'.2]
  exact ((h.closer hpos).finishQ hv ht' hd'.1 hu).trans hj
end Chambers.Fence.Crowd
