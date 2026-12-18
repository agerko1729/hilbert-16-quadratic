import AscendRailWest261
import AscendRailRate261

/-! Only the strictly descending separatrix can obstruct
the bounded middle crossing at a single-nest maximum. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles Confinement One.Stable
open Bautin.Sky (Flight first_weight first_sign res_low)
variable {p : Params} {m : Plane} {x E : ℝ}

theorem Well.no_increasing (h : Well p m) (u : Flight p)
    (hh : u.firstValue≤Bautin.Sky.slope u.b) (hl : p.q*p.t/p.k<u.firstValue)
    (ht : 0<p.field.trace m) (hc : Cross p m x) : False := by
  obtain ⟨L,R,hL,hx,hR,hf,_,hr⟩ := window hc ht hc.ray.pos le_rfl
  have hd (r : ℝ) (h : r∈Icc L x) := hr r ⟨hL.trans_le h.1,h.2.trans hR.le⟩
  obtain ⟨r,hr,hf',hg⟩ := find_cross false (f:=Confinement.delta p.field m) hx
    (fun t ht => ((hd t ht).regular h.zero).1.sub analyticAt_id) ⟨hf.le,sub_nonpos.mpr hc.fix.le⟩
  have v : Cross p m r := ⟨h.zero,h.upper,hd r hr,sub_eq_zero.mp hf'⟩
  change deriv (Confinement.delta p.field m) r≤0 at hg
  rw [delta_eq v.ray v.zero] at hg
  obtain ⟨G,hG,hP⟩ := v.ray.orbit v.zero v.fix
  have he : launch m r∈G∩markRay m := hG.symm ▸ mem_singleton _
  have hG' := h.within u hP.periodic (periodic_inside hP.periodic (enclosed_good v.surrounds v.zero) (horiz p) he.1)
  obtain ⟨T,hT,z,hz,hs,hz',_,hm⟩ := hP.multiplier
  have hi := u.log_trace hh hl hT hz (by simpa using hs 0) (fun t => hG' (hz' ▸ mem_range_self t))
  rw [hm] at hg
  exact (sub_pos.mpr (Real.one_lt_exp_iff.mpr hi)).not_ge hg

theorem WideLast.no_mirror (h : WideLast p E) (hp : LargerSide p)
    (u : Flight h.chart) : ∀ᶠ w in 𝓝 h.u, ¬Nonempty (Flight (fit p w).flipped) := by
  have hh := res_low h.range h.box
  change 0<Bautin.Sky.res h.chart (h.chart.q*h.chart.t/h.chart.k) 0 at hh
  rw [first_sign u] at hh
  have hl := sub_pos.mp (pos_of_mul_pos_right hh (first_weight u).le)
  by_cases h₁ : u.firstValue≤Bautin.Sky.slope u.b
  · rcases h.tr_nonneg.eq_or_lt with ht|ht
    · exact (u.not_weak h₁ h.range hl (h.focused_of_trace ht.symm).zero).elim
    obtain ⟨φ,hφ,c,hc,hh⟩ := h.mid_tight hp
    have hv := hc.resolve_left (fun hh => ht.ne' hh.2)
    exact (h.well.no_increasing u h₁ hl ht hv).elim
  exact u.no_both (lt_of_not_ge h₁) h.range

end Chambers.Ascend