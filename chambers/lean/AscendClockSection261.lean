/-
Copyright (C) 2026 by Alex Gerko

Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
-/
import AscendClockMap261
import AscendClockTube261

/-! Sliding a joint tube to an intermediate section.
Only on the pressure plane is that section required
to be horizontal. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Joint
open FourCycles
variable {p : Params} {a : Base → Plane} {x : ℝ} (v : Raw p a x)

section
include v
theorem Raw.fixed : next (gapD p a) (loc p x)=loc p x := by
  rw [next,v.root,zero_smul,add_zero]
theorem Raw.next_smooth : ContDiffAt ℝ 2 (next (gapD p a)) (loc p x) :=
  contDiffAt_id.add (v.disp.contDiffAt.smul contDiffAt_const)
theorem Raw.next_lim : Tendsto (next (gapD p a)) (𝓝 (loc p x)) (𝓝 (loc p x)) := by
  simpa only [v.fixed] using v.next_smooth.continuousAt.tendsto

end
namespace Window
variable {v} {L : Loop p.field}
structure Section (w : Window v L) where
  s : ℝ
  positive : 0<s
  before : s<v.T
  τ : Point → ℝ
  time_eq : τ (loc p x)=s
  smooth : ContDiffAt ℝ 2 τ (loc p x)

namespace Section
variable {w : Window v L} (c : Section w)
def maps : Maps where
  z z := w.flow (z.1+c.τ z.2,z.2)
  time u := v.time u + c.τ (next (gapD p a) u) - c.τ u
  sec u := w.flow (c.τ u,u)

theorem time : c.maps.time (loc p x) = v.T := by
  simp only [maps,v.fixed,add_sub_cancel_right]
  rfl

theorem near_time : ∀ᶠ u in 𝓝 (loc p x), c.τ u ∈ Ioo 0 v.T := by
  have he : c.τ (loc p x) ∈ Ioo 0 v.T := by rw [c.time_eq]; exact ⟨c.positive,c.before⟩
  exact c.smooth.continuousAt.eventually (isOpen_Ioo.mem_nhds he)

theorem add_mem {t : ℝ} (ht : t ∈ Icc 0 v.T) : t+c.s ∈ Icc 0 (3*v.T) := by
  constructor <;> linarith [ht.1,ht.2,c.positive,c.before]

theorem mem : c.s ∈ Icc 0 (3*v.T) := ⟨c.positive.le,by linarith [c.before,c.positive]⟩

theorem run {t : ℝ} (ht : t ∈ Icc 0 v.T) :
    c.maps.run (loc p x) t = L.z (t+c.s) := by
  simp only [Maps.run,maps,c.time_eq,w.agrees _ (c.add_mem ht)]

theorem start : c.maps.sec (loc p x) = L.z c.s := by
  simp only [maps,c.time_eq,w.agrees _ c.mem]

theorem chart : ContDiffAt ℝ 2 c.maps.sec (loc p x) := by
  have hs := w.smooth _ c.mem
  rw [←c.time_eq] at hs
  exact hs.comp (f := fun u => (c.τ u,u)) (loc p x) (c.smooth.prodMk contDiffAt_id)

theorem dtime : ContDiffAt ℝ 1 c.maps.time (loc p x) := by
  have hc : ContDiffAt ℝ 1 c.τ (loc p x) := c.smooth.of_le (by norm_num)
  have hd : ContDiffAt ℝ 1 c.τ (next (gapD p a) (loc p x)) := by rwa [v.fixed]
  exact (v.dtime.add (hd.comp _ (v.next_smooth.of_le (by norm_num)))).sub hc

theorem returns : ∀ᶠ u in 𝓝 (loc p x), c.maps.z (c.maps.time u,u) = c.maps.sec (next (gapD p a) u) := by
  filter_upwards [w.ode,v.next_lim.eventually w.ode,w.returns,time_near (v := v),
    v.next_lim.eventually c.near_time] with u hu hv hh ht hs
  have hd (b : ℝ) (ha : b ∈ Icc 0 (c.τ (next (gapD p a) u))) : b+v.time u ∈ Icc 0 (3*v.T) := by
    constructor <;> linarith [ha.1,ha.2,ht.1,ht.2,hs.2]
  have he (b : ℝ) (ha : b ∈ Icc 0 (c.τ (next (gapD p a) u))) : b ∈ Icc 0 (3*v.T) :=
    ⟨ha.1,by linarith [ha.2,hs.1,hs.2]⟩
  have h₀ : w.flow (0+v.time u,u) = w.flow (0,next (gapD p a) u) := by rw [zero_add,hh,hv.1]
  rw [next_snd] at hv
  have h := Field.segment_unique (a := 0) (b := c.τ (next (gapD p a) u))
    (f := fun t => w.flow (t+v.time u,u)) (g := fun t => w.flow (t,next (gapD p a) u))
    (fun t hh => (hu.2 _ (w.in_range (hd _ hh))).comp_add_const t (v.time u))
    (fun t hh => hv.2 _ (w.in_range (he _ hh))) h₀ ⟨hs.1.le,le_rfl⟩
  simpa only [maps,sub_add_cancel,add_comm (v.time u)] using h

theorem regular (hp : ChamberClock.admissible p) (hn : 0<c.maps.normal p (loc p x)) :
    Regular c.maps p (gapD p a) (loc p x) := by
  have hc (t : ℝ) : ContDiffAt ℝ 2 (fun u : ℝ × Point => (u.1+c.τ u.2,u.2)) (t,loc p x) :=
    (contDiffAt_fst.add (c.smooth.comp (t,loc p x) contDiffAt_snd)).prodMk contDiffAt_snd
  refine ⟨by rw [c.time]; exact v.pos,c.chart,c.dtime,v.disp.contDiffAt,?_,c.returns,hn,?_,?_,?_⟩
  · exact Eventually.of_forall (fun u => by simp [maps])
  · intro t ht
    rw [c.time] at ht
    rw [c.run ht]
    obtain ⟨d⟩ := Saddle.arcs_of_positive (ChamberClock.copy.FourCycles.Variation.Exterior.saddleRange hp) L
      ⟨0,by rw [w.begins]; simpa [Raw.start,sect,loc,FourCycles.launch] using v.upper⟩
    exact d.pos _
  · intro t ht
    rw [c.time] at ht
    have hh := w.smooth _ (c.add_mem ht)
    rw [←c.time_eq] at hh
    exact hh.comp (f := fun u : ℝ × Point => (u.1+c.τ u.2,u.2)) _ (hc _)
  · intro t ht
    rw [c.time] at ht
    have h₁ := (continuous_snd.tendsto (t,loc p x)).eventually w.ode
    have h₂ : t+c.τ (loc p x) ∈ Ioo (-w.δ) (3*v.T+w.δ) := by rw [c.time_eq]; exact w.in_range (c.add_mem ht)
    have h₃ := (hc t).continuousAt.fst.eventually (isOpen_Ioo.mem_nhds h₂)
    filter_upwards [h₁,h₃] with u hu hv
    exact (hu.2 _ hv).comp_add_const u.1 (c.τ u.2)



end Section
end Window
end Chambers.Ascend.Joint