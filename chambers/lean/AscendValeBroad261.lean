import AscendValeNorth261
import AscendValePosts261
import AscendValeSeat261
import AscendDaleClose261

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

open FourCycles One.Stable Confinement
open Bautin.Sky (Flight)
variable {L I J R : ℝ}
theorem after_rise {f : ℝ → ℝ} (hz : f r=0) (hd : 0<deriv f r) : ∀ᶠ x in 𝓝[>] r,0<f x := by
  filter_upwards [(eventually_nhdsWithin_sign_eq_of_deriv_pos hd hz).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with x hx hs
  exact sign_eq_one_iff.mp (hx.trans (sign_pos (sub_pos.mpr hs)))

theorem freedom (h : Area p) (hc : p.C<0) (hs : SimpleZeros (model p))
    (t : Stack p m) (hr : 0<deriv (δ p m) t.r) : ¬circuit (model p) := by
  intro hn
  have hq := h.ne.lt_or_gt.resolve_left fun he => hc.not_ge (h.negative_C he).le
  obtain ⟨u⟩ := flight h hq hc hs t.low.pos (crowd t.low t.mid t.lc.ne) hn
  have d := dale h hq hc t.low.pos t.low.zero
  obtain ⟨y,hy,hk,_⟩ := d.turns (Limit.simple_finite_fixed hs h.infinity) t.high u
    (after_rise (sub_eq_zero.mpr t.high.fix) hr)
  rcases t.all ⟨hk.ray,sub_eq_zero.mpr hk.fix⟩ with hh|hh|hh <;> linarith only [t.lc,t.cr,hy,hh]

theorem broad (h : Index p) (ha : 0<p.A) (hb : 0≤p.β) (hs : SimpleZeros (model p))
    (w : Waves p m L I J R) : Win p := by
  rcases lt_or_ge p.C 0 with hc|hc
  swap;exact w.firm h ha hb hc hs
  apply w.win h ha hb
  obtain ⟨t,_,_,_,_,_,hr⟩ := w.roots
  have hp := h.sink ha hb t w.sink
  exact ⟨hs,freedom (area hp t) hc hs t (lt_of_le_of_ne hr (w.simple hp.mode t.high).symm)⟩

theorem all_supported (p : Params) : Support p :=
  Eventually.of_forall fun _ _ _ _ _ _ w h hs => broad h.toIndex h.pos (h.theta.trans h.back).le hs w

theorem side_win {b : Bool} (h : Index p) (ha : 0<p.A) (hb : 0≤p.β) (hv : side p b)
    (w : Waves p m L I J R) : Win p := by
  obtain ⟨s,_⟩ := w.roots
  have hh := area (h.sink ha hb s w.sink) s
  exact broad h ha hb (hh.open_side w.zero w.pos (good_det s.good) hv) w

theorem nearby_win {b : Bool} {a : Patch → Plane} (h : Mark p) (hp : Pin p (vertex p) a) :
    ∀ᶠ z in 𝓝 (code p),depth z<0 →side (form z) b → Breach (form z) (a z) → Win (form z) := by
  have ha := h.toArea.pos
  have hb := h.theta.trans h.toArea.back
  have hs : 0<(a (code p)).2 := by rw [hp.point];exact ha
  have ht := h.toArea.toIndex
  filter_upwards [Index.stays (v:=code p) ht,(params_cont (v:=code p) ht ha).2.1.eventually_mem (Ioi_mem_nhds hb),
    continuousAt_snd.fst.eventually_mem (Ioi_mem_nhds ha),hp.trueAt,
    hp.smooth.continuousAt.snd.eventually_mem (Ioi_mem_nhds hs)] with z hi hb ha he hy ht hv hh
  obtain ⟨L,J,R,w,hJ⟩ := hh
  obtain ⟨s,hs⟩ := negative_pulse hi ha he hy ht w.between w.span w.low hJ w.high
  exact side_win hi ha hb.le hv hs

end Chambers.Ascend.Basin.Vale
