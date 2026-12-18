import SkiesVisit261

/-! Comparison of the two folded excursion durations gives a
strict inequality for the integrated divergence. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies
open FourCycles FourCycles.Perko.Chart FourCycles.Response FourCycles.Excursion
variable {c : Perko.Chart} {L : Loop c.field} {ε s : ℝ} {r : Visits L}

namespace Scheme.Wing
variable {g : Scheme r} (v : g.Wing) (p : Passage r ε)

def leg : Leg 0 v.top ε (force c ∘ v.X) where
  speed := v.rate p
  clock := v.elapsed p
  cont := by
    have hc : Continuous (scaled L) := continuous_iff_continuousAt.mpr fun t => (scaled_velocity L t).continuousAt
    exact continuousOn_const.mul ((hc.comp p.cont).comp_continuousOn v.cont)
  ctime := by
    have hc : Continuous (clock r) := continuous_iff_continuousAt.mpr fun t => (clock_deriv r t).continuousAt
    exact continuousOn_const.mul (((hc.comp p.cont).comp_continuousOn v.cont).sub continuousOn_const)
  pos _ hx := v.moving p (v.mid hx)
  energy _ hx := (v.equations p hx).1
  time _ hx := (v.equations p hx).2

def flight : Flight (force c ∘ v.X) where
  h := v.top
  h_pos := v.hp
  p := v.leg (.fall r)
  n := v.leg (.rise r)
  p_zero := by simp [leg,elapsed,time,v.start]
  n_zero := by simp [leg,elapsed,time,v.start]
  p_rest := v.halt _
  n_rest := v.halt _
  p_pos := v.moving _ (by rw [v.start];exact g.middle)
  n_pos := v.moving _ (by rw [v.start];exact g.middle)
  continuous := by
    intro x hx
    have hp := v.all ⟨hx.1.le,hx.2⟩
    exact (force_cont (r.low.trans_le hp.1) (g.DN hp (v.off hx))).comp_continuousWithinAt
      ((v.cont.mono Ioc_subset_Icc_self) x hx)

theorem matched (w : g.Wing) : v.flight.Match w.flight := by
  constructor <;> simp only [flight,leg,rate,time,v.start,w.start]

theorem duration : v.flight.duration = clock r (r.d g.m)-clock r (r.d (v.X v.top))+
      clock r (r.u (v.X v.top))-clock r (r.u g.m) := by
  change -1*(clock r (r.d (v.X v.top))-clock r (r.d g.m)) +
    1*(clock r (r.u (v.X v.top))-clock r (r.u g.m)) = _
  ring
end Scheme.Wing

theorem clock_cycle (r : Visits L) :
    clock r (r.d r.l) - clock r (r.u r.l) = ∫ t in 0..L.T, c.field.trace (L.z t) := by
  have hp : Function.Periodic (fun t => c.field.trace (L.z t)) L.T := fun t => congrArg _ (L.per t)
  have he := hp.intervalIntegral_add_eq (r.u r.l) 0
  rw [zero_add,←r.bottom] at he
  have hw : u L (r.d r.l) = u L (r.u r.l) := by unfold u y;rw [r.bottom,L.per]
  rw [clock,clock,intervalIntegral.integral_same,he,hw];ring

theorem Scheme.integrated (g : Scheme r)
    (he : ∀ x ∈ Ioc g.m r.h, 0 < force c x) (he' : AntitoneOn (force c) (Ioc g.m r.h))
    (hi' : ∀ x ∈ Ico r.l g.m, ∀ y ∈ Ico r.l g.m, y < x → 0 < force c x → force c x < force c y) :
    0 < ∫ t in 0..L.T, c.field.trace (L.z t) := by
  obtain ⟨i,il,im⟩ := g.inner
  obtain ⟨e,eh,em⟩ := g.outer
  have hx (x : ℝ) (h : x ∈ Ioc 0 i.top) : i.X x ∈ Ico r.l g.m :=
    ⟨(i.all ⟨h.1.le,h.2⟩).1,(im x ⟨h.1.le,h.2⟩).lt_of_ne (i.off h)⟩
  have hy (x : ℝ) (h : x ∈ Ioc 0 e.top) : e.X x ∈ Ioc g.m r.h :=
    ⟨(em x ⟨h.1.le,h.2⟩).lt_of_ne' (e.off h),(e.all ⟨h.1.le,h.2⟩).2⟩
  have hd : i.flight.duration < e.flight.duration := by
    apply durations (e.matched i) (fun x h => he _ (hy x h))
    · intro x h₁ y h₂ ht
      apply he' (hy x h₁) (hy y h₂)
      by_contra! hh
      have hw := g.high (Ioc_subset_Icc_self (hy _ h₂)) (Ioc_subset_Icc_self (hy _ h₁)) hh
      rw [e.inv _ ⟨h₁.1.le,h₁.2⟩,e.inv _ ⟨h₂.1.le,h₂.2⟩] at hw
      exact hw.not_ge ht
    intro x h₁ y h₂ ht hp
    refine hi' _ (hx x h₁) _ (hx y h₂) ?_ hp
    by_contra! hh
    have hw := g.low.antitoneOn (Ico_subset_Icc_self (hx _ h₁)) (Ico_subset_Icc_self (hx _ h₂)) hh
    rw [i.inv _ ⟨h₁.1.le,h₁.2⟩,i.inv _ ⟨h₂.1.le,h₂.2⟩] at hw
    exact ht.not_ge hw
  rw [i.duration,e.duration,il,eh,r.top] at hd
  rw [←clock_cycle r]
  linarith only [hd]

end Chambers.Skies
