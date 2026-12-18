import FourCycles.AfterCrossing

/-! Monotonicity required only above the equilibrium force.
The stretched-leg comparison uses the excursion machinery of FourCycles. -/
open Set FourCycles.Excursion
noncomputable section
namespace Chambers.Skies

theorem durations {E I : ℝ → ℝ} {e : Flight E} {i : Flight I}
    (hm : e.Match i) (hp : ∀ x ∈ Ioc 0 e.h, 0 < E x) (ha : AntitoneOn E (Ioc 0 e.h))
    (hb : ∀ x ∈ Ioc 0 i.h, ∀ y ∈ Ioc 0 i.h, x < y → 0 < I x → I x < I y) :
    i.duration < e.duration := by
  obtain ⟨c,hc,hs⟩ := hm.equal_force
  have hl := hc.2.trans_le (min_le_left _ _)
  have hr := hc.2.trans_le (min_le_right _ _)
  have he : c ∈ Ioc 0 e.h := ⟨hc.1,hl.le⟩
  have hi : c ∈ Ioc 0 i.h := ⟨hc.1,hr.le⟩
  let s : e.Switch i := ⟨c,hc.1,hl,hr,by
    intro x hx
    have hh := ha ⟨hx.1,hx.2.le.trans hl.le⟩ he hx.2.le
    rcases le_or_gt (I x) 0 with hn|hn
    · exact hn.trans_lt ((hp _ he).trans_le hh)
    exact (hb x ⟨hx.1,hx.2.le.trans hr.le⟩ c hi hx.2 hn).trans_le (hs ▸ hh),by
    intro x hx
    have hh := ha he ⟨hc.1.trans hx.1,hx.2.trans (min_le_left _ _)⟩ hx.1.le
    exact (hh.trans_eq hs).trans_lt (hb c hi x ⟨hc.1.trans hx.1,hx.2.trans (min_le_right _ _)⟩ hx.1
      (hs ▸ hp _ he))⟩
  have hl := s.higher hm
  let k := (e.h - s.c) / (i.h - s.c)
  have hh := sub_pos.mpr s.right
  have hk : 1 < k := (lt_div_iff₀ hh).mpr (by linarith)
  have he : stretch s.c k i.h = e.h := by
    unfold stretch k
    rw [div_mul_cancel₀ _ hh.ne']
    ring
  have hf (x : ℝ) (hx : x ∈ Ioo s.c i.h) : E (stretch s.c k x)/k < I x := by
    have hx' := s.pos.trans hx.1
    have hu : x ≤ stretch s.c k x := by
      unfold stretch;linarith only [mul_nonneg (sub_nonneg.mpr hk.le) (sub_nonneg.mpr hx.1.le)]
    have hv : stretch s.c k x ∈ Ioc 0 e.h :=
      ⟨hx'.trans_le hu,((stretch_mono (zero_lt_one.trans hk)) hx.2).le.trans_eq he⟩
    have hw := hu.trans hv.2
    exact ((div_le_self (hp _ hv).le hk.le).trans (ha ⟨hx',hw⟩ hv hu)).trans_lt
      (s.after x ⟨hx.1,le_min hw hx.2.le⟩)
  have h₁ := (e.p.restrict s.pos.le le_rfl).dilated_longer (i.p.restrict s.pos.le le_rfl)
    s.right (by positivity) he le_rfl e.p_rest hf
  have h₂ := (e.n.restrict s.pos.le le_rfl).dilated_longer (i.n.restrict s.pos.le le_rfl)
    s.right (by positivity) he (by norm_num) e.n_rest hf
  dsimp only [Leg.restrict] at h₁ h₂
  obtain ⟨ht₁, ht₂⟩ := s.initial_times hm
  unfold Flight.duration
  linarith


end Chambers.Skies
