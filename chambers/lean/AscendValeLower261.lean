import AscendValeChallenge261
import AscendRimClose261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}


open FourCycles Confinement One.Stable
open Skies.Median (Crowded)
open Bautin.Sky (Rim)
variable {I J : ℝ}
structure Under (p : Params) (m : Plane) (I J : ℝ) : Prop where
  index : Index p
  pos : 0<p.A
  beta : 0≤p.β
  zero : p.field.eval m=0
  upper : 0<m.2
  sink : p.field.trace m<0
  det : 0<p.field.det m
  passive : ∃ b,side p b
  ij : I<J
  span : ∀ s∈Icc I J,HasRay p.field m s
  up : 0<δ p m I
  down : δ p m J<0

namespace Under
variable (h : Under p m I J)
include h
theorem left : 0<I := (h.span _ ⟨le_rfl,h.ij.le⟩).pos
theorem mid : ∃ r∈Ioo I J,Cross p m r := by
  obtain ⟨u,hu,hfix,_⟩ := find_cross false (f:=δ p m) h.ij
    (fun r hr => ((h.span r hr).regular h.zero).1.sub analyticAt_id) ⟨h.up.le,h.down.le⟩
  have hl := hu.1.lt_of_ne fun he=>h.up.ne' (he ▸ hfix)
  have hr := hu.2.lt_of_ne fun he=>h.down.ne (he ▸ hfix)
  exact ⟨u,⟨hl,hr⟩,h.zero,h.upper,h.span u hu,sub_eq_zero.mp hfix⟩
theorem crowd : Crowded (model p) m := by
  obtain ⟨r,hr,H⟩ := h.mid
  obtain ⟨L,Q,hL,hl,hQ,hs,_,hv⟩ := sink_window H h.sink h.left hr.1.le
  have he (x : ℝ) (hx : x∈Icc L I) := hv x ⟨hL.trans_le hx.1,hx.2.trans (hr.1.trans hQ).le⟩
  obtain ⟨u,hu,hfix,_⟩ := find_cross true (f:=δ p m) hl
    (fun x hx => ((he x hx).regular h.zero).1.sub analyticAt_id) ⟨hs.le,h.up.le⟩
  exact Vale.crowd ⟨h.zero,h.upper,he _ hu,sub_eq_zero.mp hfix⟩ H (hu.2.trans_lt hr.1).ne

theorem make (hh : Above p m J) : tall p m J := by
  obtain ⟨r,hr,H⟩ := h.mid
  obtain ⟨R,hR,hF,hup⟩ := hh
  obtain ⟨L,Q,hL,hl,hQ,hs,_,hv⟩ := sink_window H h.sink h.left hr.1.le
  have hw : Waves p m L I J R := by
    refine ⟨h.zero,h.upper,h.sink,hl,h.ij,hR,?_,hs,h.up,h.down,hup⟩
    intro t ht
    rcases le_total t I with hy|hy
    · exact hv _ ⟨hL.trans_le ht.1,hy.trans (hr.1.trans hQ).le⟩
    rcases le_total t J with hz|hz
    · exact h.span _ ⟨hy,hz⟩
    exact hF _ ⟨hz,ht.2⟩
  obtain ⟨b,hb⟩ := h.passive
  have hh := side_win h.index h.pos h.beta hb hw
  obtain ⟨s,_,_,hu,_⟩ := hw.roots
  exact ⟨hh.1,hh.2.1,h.sink,s,hu.1⟩

theorem simple (ha : Area p) : SimpleZeros (model p) :=
  h.passive.elim fun _ hs=>ha.open_side h.zero h.upper h.det hs

theorem tests (ha : Area p) (hc : ¬circuit (model p)) : Tests p m I J :=
  ⟨h.index,h.pos,h.beta,h.zero,h.upper,h.sink,h.det,fun _=>⟨h.simple ha,hc⟩,h.ij,h.left,h.up,h.down⟩
end Under

theorem high_test (h : tall p m J) (hJ : 0<J) : Above p m J := by
  obtain ⟨L,R,hL,hR,ht,hs⟩ := h.test (half_pos hJ) (half_lt_self hJ)
  exact ⟨R,hR,fun s hv => ht _ ⟨(hL.trans (half_lt_self hJ)).le.trans hv.1,hv.2⟩,hs⟩

theorem no_rim (h : tall p m J) (hc : p.C<0) : ¬Nonempty (Rim p) := by
  rintro ⟨u⟩
  obtain ⟨hu,ha,ht,t,_⟩ := h
  have d := dale ha u.left hc t.low.pos t.low.zero
  obtain ⟨y,hy,hk,_⟩ := d.rim_turns (Limit.simple_finite_fixed (simple_of_mem hu) ha.infinity) t.high u
    (after_rise (sub_eq_zero.mpr t.high.fix) (slopes t hu ht).2.2)
  rcases t.all ⟨hk.ray,sub_eq_zero.mpr hk.fix⟩ with hh|hh|hh <;> linarith only [t.lc,t.cr,hy,hh]

end Chambers.Ascend.Basin.Vale
